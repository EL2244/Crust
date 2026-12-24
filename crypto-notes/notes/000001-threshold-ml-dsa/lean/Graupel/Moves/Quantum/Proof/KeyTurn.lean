import Graupel.Moves.Proof.RareSane
import Graupel.Moves.Proof.UntilRun
import Graupel.Moves.Quantum.Proof.UpperPlan
/-! # One call to the stores, as a function of the values that its reads give -/
noncomputable section
namespace Graupel.Reshare.Moves.Named
open Classical Finset Common Common.Hop Graupel.Reshare.Moves.Rare
open Function hiding eval
variable {E : Evaluator} {L : Line} {kem : Kem} {α : Type}

/-- A read names the key, if the stores know a name for it, the key and the input. -/
abbrev Raw (L : Line) (kem : Kem) := Option (Label L kem.CT) × Key × PrfIn kem.CT
abbrev Raw.Ans (ρ : Raw L kem) : Type := ρ.2.2.Ans
abbrev Val (L : Line) (kem : Kem) := (ρ : Raw L kem) → ρ.Ans
/-- The means in which each read is a call. -/
def raw : Means L kem (Raw.Ans (L := L) (kem := kem)) := means (fun k x => call (none, k, x)) fun _ h k x => call (some h, k, x)
section
variable (g : Val L kem) (v : Vault L kem) (s : Seat L) (u : Under kem.CT) (k : Key) (x : PrfIn kem.CT)
/-- The value at x under the key k with the name r. -/
def worth (r : Option (Label L kem.CT)) : x.Ans := g (r, k, x)
/-- The read of s at the place u of its store, and its value. -/
def seen : Raw L kem := (aim v s u k x, k, x)
def peek : x.Ans := worth g k x (aim v s u k x)
theorem eval_ask : eval g (v.ask raw k x) = (worth g k x (v.shown k x), more v [.asked k x]) ∧ asked g (v.ask raw k x) = [(v.shown k x, k, x)] := by
  rw [Vault.ask, eval_map, asked_map]
  rcases v.shown k x with _ | h <;> exact ⟨rfl, rfl⟩
theorem eval_prf (ek) : eval g (supply raw s ek (.prf u k x) v) = (peek g v s u k x, more v (marks v s u k x)) ∧
    asked g (supply raw s ek (.prf u k x) v) = [seen v s u k x] := by
  simp only [supply, Vault.read, peek, seen, aim, marks]
  rcases v.label s u with _ | h
  · simp only [eval_map, asked_map, eval_ask]; exact ⟨rfl, rfl⟩
  · by_cases o : v.Hidden h
    · simp only [o, if_true, eval_map, asked_map, Option.filter, decide_true, Option.some_or]
      exact ⟨Prod.ext rfl (by cases x <;> rfl), rfl⟩
    · simp only [o, if_false, eval_map, asked_map, eval_ask, Option.filter, decide_false]; exact ⟨rfl, rfl⟩
end
theorem quiet_seen {v : Vault L kem} {n s u k x} (a : Quiet v n) : seen (more v n) s u k x = seen v s u k x := by
  simp only [seen, aim, a.shown, a.label]; rfl
theorem quiet_peek {g : Val L kem} {v n s u k x} (a : Quiet v n) : peek g (more v n) s u k x = peek g v s u k x := by
  simp only [peek, aim, a.shown, a.label]; rfl

/-! ## The calls of a machine -/
variable (F : Prims E L kem.CT) (g : Val L kem) (v : Vault L kem) (s : Seat L) (ek : Seat L → kem.EK)
/-- The value of a read at a place of the store. -/
def look (u : Under kem.CT) (x : PrfIn kem.CT) : x.Ans := peek g v s u (keyAt (v.ring s) u) x
/-- The new capsule with its secret. -/
def capsule (me : Number) (fresh : Seed) (k : Number) (tid : Digest) (d : Seat L) : kem.CT × Key :=
  kem.encaps (if d ∈ v.fallen then ek d else v.keys d)
    (look g v s (coinAt s me) (.capsule me fresh k tid))
/-- The stored pair keys of a new share. -/
def pairs (r : ℕ) (rid : Digest) (j : Party) : Key :=
  if j = s.2 then 0 else look g v s (.made r (newNo j)) (.stored rid (min s.2 j) (max s.2 j))
/-- The reply. -/
def said : (x : KeyCall L kem.CT) → x.Ans
  | .sign j x => look g v s (.held j) (.base x)
  | .draw me fresh d view => look g v s (coinAt s me) (.draw me fresh d view)
  | .send _ me fresh k tid d => (capsule g v s ek me fresh k tid d).1
  | .link .. | .keep .. => ()
  | .point r me k rid pad => look g v s (.made r k) (.point rid (min me k) (max me k) pad)
  | .tag ref x => look g v s (refAt ref) (.tag x)
  | .test ref x t => decide (look g v s (refAt ref) (.tag x) = t)
/-- The events of the reads and of the capsule, newest first. -/
def logged : KeyCall L kem.CT → List (Event L kem.CT)
  | .sign j x => trace v s (.held j) (.base x)
  | .draw me fresh d view => trace v s (coinAt s me) (.draw me fresh d view)
  | .send _ me fresh k tid d => let y := capsule g v s ek me fresh k tid d
      .wrapped y.1 y.2 s d (d ∉ v.fallen) :: trace v s (coinAt s me) (.capsule me fresh k tid)
  | .link r me k tid got => ((v.ring s).sent r k).elim [] fun y =>
      marks v s (.got got) (opened .own v s r me k tid got y) (half me k tid y.1 got k me) ++
        marks v s (.sent r k y.1) y.2 (half me k tid y.1 got me k)
  | .point r me k rid pad => trace v s (.made r k) (.point rid (min me k) (max me k) pad)
  | .tag ref x | .test ref x _ => trace v s (refAt ref) (.tag x)
  | .keep r rid handle share N => trace v s .hk (.coinKey handle (record F s.2 share N (pairs g v s r rid))) ++ stored v s r rid
/-- The new store. -/
def ringed : KeyCall L kem.CT → Ring kem
  | .send r me fresh k tid d => { v.ring s with sent := put (v.ring s).sent r k (some (capsule g v s ek me fresh k tid d)) }
  | .link r me k tid got => ((v.ring s).sent r k).elim (v.ring s) fun y => { v.ring s with
      sent := put (v.ring s).sent r k none
      made := put (v.ring s).made r k (xor (peek g v s (.sent r k y.1) y.2 (half me k tid y.1 got me k))
        (peek g v s (.got got) (opened .own v s r me k tid got y) (half me k tid y.1 got k me))) }
  | .keep r rid handle share N => { v.ring s with
      held := update (pairs g v s r rid) s.2 (look g v s .hk (.coinKey handle (record F s.2 share N (pairs g v s r rid)))) }
  | _ => v.ring s
theorem eval_need (u k x) : eval g ((need u k x).serve (supply raw s ek) v) = (peek g v s u k x, more v (marks v s u k x)) :=
  (congrArg (eval g) (serve_call ..)).trans (eval_prf ..).1
theorem eval_pairs {N : ℕ} (c : Fin N → Prop) [DecidablePred c] (u : Fin N → Under kem.CT) (k : Fin N → Key) (rid) (a b : Fin N → Party) {n} (q : Quiet v n) :
    eval g (Prog.serve (supply raw s ek) (each N fun j => if c j then pure (0 : Key) else need (u j) (k j) (.stored rid (a j) (b j))) (more v n)) =
      (fun j => if c j then 0 else peek g v s (u j) (k j) (.stored rid (a j) (b j)),
        more v (((List.finRange N).reverse.flatMap fun j => if c j then [] else marks v s (u j) (k j) (.stored rid (a j) (b j))) ++ n)) := by
  induction N generalizing n with
  | zero => exact Prod.ext (funext fun i => i.elim0) rfl
  | succ N ih =>
    have o : eval g (Prog.serve (supply raw s ek) (if c 0 then pure (0 : Key) else need (u 0) (k 0) (.stored rid (a 0) (b 0))) (more v n)) =
        (if c 0 then 0 else peek g v s (u 0) (k 0) (.stored rid (a 0) (b 0)),
          more v ((if c 0 then [] else marks v s (u 0) (k 0) (.stored rid (a 0) (b 0))) ++ n)) := by
      split
      · rfl
      · exact (eval_need ..).trans (by rw [quiet_peek q, q.marks, more_more])
    rw [each_succ, eval_serve_bind, o, eval_serve_bind, ih _ _ _ _ _ (Quiet.append (by split; exacts [nofun, quiet_marks]) q)]
    refine Prod.ext (funext fun i => by cases i using Fin.cases <;> rfl) ?_
    simp [List.finRange_succ, List.flatMap_map, ← List.map_reverse]
theorem eval_store (x : KeyCall L kem.CT) : eval g ((store F s.2 x (v.ring s)).serve (supply raw s ek) v) =
    ((said g v s ek x, ringed F g v s ek x), more v (logged F g v s ek x)) := by
  have coin (me : Number) (x : PrfIn kem.CT) : (if me.val < 128 then fun x => call (R := Need.Ans (L := L)) (Need.prf (.held s.2) ((v.ring s).held s.2) x)
      else fun x => call (R := Need.Ans) (Need.prf .hk (v.ring s).hk x)) x = need (coinAt s me) (keyAt (v.ring s) (coinAt s me)) x := by
    by_cases o : me.val < 128 <;> simp only [coinAt, o, if_true, if_false] <;> rfl
  have one {β : Type} (u x) (f : PrfIn.Ans x → β) : eval g ((f <$> need u (keyAt (v.ring s) u) x).serve (supply raw s ek) v) =
      (f (look g v s u x), more v (trace v s u x)) := by rw [serve_map, eval_map, eval_need]; rfl
  rcases x with ⟨j, x⟩ | ⟨me, fresh, d, view⟩ | ⟨r, me, fresh, k, tid, d⟩ | ⟨r, me, k, tid, got⟩ | ⟨r, me, k, rid, pad⟩ | ⟨ref, x⟩ | ⟨ref, x, t⟩ |
    ⟨r, rid, handle, share, N⟩
  · exact one (.held j) (.base x) _
  · simp only [store, coin]; exact one _ (.draw me fresh d view) _
  · simp only [store, coin]
    exact (eval_serve_bind g _ (need _ _ (.capsule me fresh k tid)) ..).trans (by rw [eval_need]; rfl)
  · simp only [store, said, ringed, logged]
    rcases (v.ring s).sent r k with _ | ⟨c, mine⟩
    · rfl
    refine (eval_serve_bind g _ (need (.sent r k c) mine (half me k tid c got me k)) ..).trans ?_
    rw [eval_need]
    refine (eval_serve_bind g _ (need (.got got) (opened .own v s r me k tid got (c, mine)) (half me k tid c got k me)) ..).trans ?_
    rw [eval_need, quiet_peek quiet_marks, quiet_marks.marks, more_more]; rfl
  · exact one (.made r k) (.point ..) _
  · cases ref; exacts [one (.held _) (.tag x) _, one (.made ..) (.tag x) _]
  · cases ref; exacts [one (.held _) (.tag x) _, one (.made ..) (.tag x) _]
  · refine (eval_serve_bind ..).trans ?_
    have := eval_pairs g v s ek (· = s.2) (fun j => .made r (newNo j)) (fun j => (v.ring s).made r (newNo j)) rid (min s.2) (max s.2) (n := []) nofun
    rw [List.append_nil] at this
    erw [this]
    refine (congrArg (eval g) (serve_map ..)).trans ((eval_map ..).trans ?_)
    erw [eval_need, quiet_peek (quiet_stored v s r rid), (quiet_stored v s r rid).marks, more_more]; rfl
/-- The reply and the stores after a call. -/
def turn : (x : Door L kem) → Vault L kem → x.Reply × Vault L kem
  | .key s ek x, v => (said g v s ek x, v.after (more v (logged F g v s ek x)) s (ringed F g v s ek x) x)
  | .ask k x, v => (worth g k x (v.shown k x), more v [.asked k x])
  | .fall s share, v => (v.start s, { more v ((v.origin s).elim [] fun o =>
      [.used (.hk s) (v.ring s).hk (.coinKey o.2.1 (record F s.2 share o.2.2 (v.ring s).held)) true]) with fallen := insert s v.fallen })
  | .join rid b, v => ((), v.join rid b)
  | .pick keys, v => let r s := picked (· ∈ v.fallen) keys s (v.start s); ((), { v with ring := r, start := r })
theorem eval_stores (x v) : eval g (stores F raw x v) = turn F g x v := by
  rcases x with _ | _ | ⟨s, _⟩ | _ | _
  · rw [stores, eval_map, eval_store]; rfl
  · exact (eval_ask ..).1
  · simp only [stores, turn]; cases v.origin s <;> rfl
  all_goals rfl
theorem noDraw_ask (k x) : NoDraw (v.ask raw k x) := noDraw_map _ (by cases v.shown k x <;> exact noDraw_call _)
theorem noDraw_supply (y v) : NoDraw (supply raw s ek y v) := by
  rcases y with _ | _ | _
  · simp only [supply, Vault.read]
    split
    · split; exacts [noDraw_map _ (noDraw_call _), noDraw_map _ (noDraw_ask _ _ _)]
    · exact noDraw_map _ (noDraw_ask _ _ _)
  all_goals trivial
theorem noDraw_stores (x v) : NoDraw (stores F raw x v) := by
  rcases x with ⟨s, ek, x⟩ | _ | _ | _ | _
  · refine noDraw_map _ (noDraw_serve ?_ (noDraw_supply s ek) _)
    · rcases x with _ | _ | _ | _ | _ | ⟨_ | _, _⟩ | ⟨_ | _, _, _⟩ | _ <;> simp only [store]
      case link => cases (v.ring s).sent _ _; exacts [trivial, fun _ _ _ => trivial]
      case keep => exact noDraw_bind (noDraw_each fun j => by split; exacts [trivial, noDraw_call _]) fun _ => noDraw_map _ (noDraw_call _)
      case send => split <;> exact fun _ _ => trivial
      case draw => split <;> exact fun _ => trivial
      all_goals exact fun _ => trivial
  · exact noDraw_ask _ _ _
  all_goals trivial
/-- The new events of a call, newest first. -/
def news : Door L kem → Vault L kem → List (Event L kem.CT)
  | .key s ek x, v => (match x with
      | .keep r rid _ share N => [.recorded (.record share fun j => if j.val < N then some (if j = s.2 then 0 else pairs g v s r rid j) else none)]
      | _ => []) ++ logged F g v s ek x
  | .ask k x, _ => [.asked k x]
  | .fall s share, v => (v.origin s).elim [] fun o => [.used (.hk s) (v.ring s).hk (.coinKey o.2.1 (record F s.2 share o.2.2 (v.ring s).held)) true]
  | _, _ => []
theorem turn_log (x v) : (turn F g x v).2.log = news F g x v ++ v.log := by
  rcases x with ⟨s, ek, x⟩ | _ | _ | _ | _ <;> try rfl
  cases x <;> try rfl
  · simp only [turn, Vault.after]; split <;> rfl
  · simp only [turn, Vault.after, news, ringed, Vault.note, more, List.cons_append, List.nil_append]
    congr 3; funext j; by_cases o : j = s.2 <;> simp [o]

/-! ## The reads of a call -/
/-- The reads of a call, newest first. -/
def reads : KeyCall L kem.CT → List (Read kem)
  | .sign j x => [readAt v s (.held j) (.base x)]
  | .draw me fresh d view => [readAt v s (coinAt s me) (.draw me fresh d view)]
  | .send _ me fresh k tid _ => [readAt v s (coinAt s me) (.capsule me fresh k tid)]
  | .link r me k tid got => ((v.ring s).sent r k).elim [] fun y =>
      [(.got got, opened .own v s r me k tid got y, half me k tid y.1 got k me), (.sent r k y.1, y.2, half me k tid y.1 got me k)]
  | .point r me k rid pad => [readAt v s (.made r k) (.point rid (min me k) (max me k) pad)]
  | .tag ref x | .test ref x _ => [readAt v s (refAt ref) (.tag x)]
  | .keep r rid handle share N => readAt v s .hk (.coinKey handle (record F s.2 share N (pairs g v s r rid))) ::
      ((List.finRange 128).reverse.filter (· ≠ s.2)).map fun j => readAt v s (.made r (newNo j)) (.stored rid (min s.2 j) (max s.2 j))
/-- The record of a new share, or the new capsule. -/
def closing : KeyCall L kem.CT → List (Event L kem.CT)
  | .keep r rid _ share N => [.recorded (.record share fun j => if j.val < N then some (if j = s.2 then 0 else pairs g v s r rid j) else none)]
  | .send _ me fresh k tid d => let y := capsule g v s ek me fresh k tid d; [.wrapped y.1 y.2 s d (d ∉ v.fallen)]
  | _ => []
theorem news_key (x) : news F g (.key s ek x) v =
    closing g v s ek x ++ (reads F g v s x).flatMap fun r => marks v s r.1 r.2.1 r.2.2 := by
  cases x <;> simp only [news, logged, closing, reads, readAt, trace, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append,
    List.cons_append]
  · cases (v.ring s).sent _ _ <;> simp
  · congr 2
    rw [stored, List.flatMap_map]
    induction (List.finRange 128).reverse with
    | nil => rfl
    | cons j l ih => rw [List.flatMap_cons, ih]; by_cases o : j = s.2 <;> simp [o, trace]
theorem reads_length (x) : (reads F g v s x).length ≤ 128 := by
  cases x <;> simp only [reads, List.length_cons, List.length_nil] <;> try omega
  · cases (v.ring s).sent _ _ <;> simp
  · have := List.length_filter_lt_length_iff_exists (l := (List.finRange 128).reverse) (p := (· ≠ s.2)) |>.2 ⟨s.2, by simp, by simp⟩
    simp only [List.length_map, List.length_reverse, List.length_finRange] at this ⊢
    omega
/-- The reads of a call but that of a new coin key. They do not depend on values. -/
def firsts : KeyCall L kem.CT → List (Read kem)
  | .keep r rid .. => ((List.finRange 128).reverse.filter (· ≠ s.2)).map fun j => readAt v s (.made r (newNo j)) (.stored rid (min s.2 j) (max s.2 j))
  | x => reads F (fun _ => Classical.arbitrary _) v s x
def raws : Door L kem → List (Raw L kem)
  | .key s _ x => (firsts F v s x).map fun r => seen v s r.1 r.2.1 r.2.2
  | .ask k x => [(v.shown k x, k, x)]
  | _ => []
theorem reads_plain {x} (o : ¬ Keeps x) : reads F g v s x = firsts F v s x := by cases x <;> first | rfl | exact (o trivial).elim
theorem firsts_sub (x) : firsts F v s x ⊆ reads F g v s x := by
  cases x <;> first | exact List.Subset.refl _ | exact List.subset_cons_self ..
theorem asked_serve_bind {Q Z σ β : Type} {R : Q → Type} {V : Z → Type} (g : (z : Z) → V z) (h : (x : Q) → σ → Prog Z V (R x × σ))
    (p : Prog Q R α) (f : α → Prog Q R β) (t : σ) :
    asked g ((p >>= f).serve h t) = asked g ((f (eval g (p.serve h t)).1).serve h (eval g (p.serve h t)).2) ++ asked g (p.serve h t) := by
  rw [serve_seq, asked_bind]
theorem asked_need (u k x) : asked g ((need u k x).serve (supply raw s ek) v) = [seen v s u k x] :=
  (congrArg (asked g) (serve_call ..)).trans (eval_prf ..).2
theorem asked_pairs {N : ℕ} (c : Fin N → Prop) [DecidablePred c] (u : Fin N → Under kem.CT) (k : Fin N → Key) (rid) (a b : Fin N → Party) {n} (q : Quiet v n) :
    ∀ ρ ∈ asked g (Prog.serve (supply raw s ek) (each N fun j => if c j then pure (0 : Key) else need (u j) (k j) (.stored rid (a j) (b j))) (more v n)),
      ∃ j, ¬ c j ∧ ρ = seen v s (u j) (k j) (.stored rid (a j) (b j)) := by
  induction N generalizing n with
  | zero => exact fun _ m => nomatch m
  | succ N ih =>
    intro ρ m
    rw [each_succ, asked_serve_bind, asked_serve_bind] at m
    by_cases o : c 0
    · simp only [o, if_true] at m
      obtain ⟨j, z⟩ := ih _ _ _ _ _ q ρ (by simpa using m)
      exact ⟨j.succ, z⟩
    · simp only [o, if_false] at m
      erw [eval_need, asked_need, q.marks, more_more, quiet_seen q] at m
      rcases List.mem_append.1 m with m | m
      · obtain ⟨j, z⟩ := ih _ _ _ _ _ (quiet_marks.append q) ρ (by simpa using m)
        exact ⟨j.succ, z⟩
      · exact ⟨0, o, List.mem_singleton.1 m⟩
/-- A call that keeps a share reads the pair keys and then the coin key. -/
theorem keep_split (r rid handle share N) : ∃ p : Prog (Raw L kem) Raw.Ans ((Party → Key) × Vault L kem), NoDraw p ∧
    (∀ g, eval g p = (pairs g v s r rid, more v (stored v s r rid)) ∧ ∀ ρ ∈ asked g p, ρ ∈ raws F v (.key s ek (.keep r rid handle share N))) ∧
    stores F raw (.key s ek (.keep r rid handle share N)) v = p >>= fun y =>
      (fun c => ((), v.after c.2 s { v.ring s with held := update y.1 s.2 c.1 } (.keep r rid handle share N))) <$>
        supply raw s ek (.prf .hk (v.ring s).hk (.coinKey handle (record F s.2 share N y.1))) y.2 := by
  refine ⟨Prog.serve (supply raw s ek) (each 128 fun j => if j = s.2 then pure (0 : Key) else
    need (.made r (newNo j)) ((v.ring s).made r (newNo j)) (.stored rid (min s.2 j) (max s.2 j))) v, ?_, fun g => ⟨?_, fun ρ m => ?_⟩, ?_⟩
  · exact noDraw_serve (noDraw_each fun j => by split; exacts [trivial, noDraw_call _]) (noDraw_supply s ek) _
  · have := eval_pairs g v s ek (· = s.2) (fun j => .made r (newNo j)) (fun j => (v.ring s).made r (newNo j)) rid (min s.2) (max s.2) (n := []) nofun
    rw [List.append_nil] at this
    exact this
  · obtain ⟨j, o, rfl⟩ := asked_pairs g v s ek (· = s.2) (fun j => .made r (newNo j)) (fun j => (v.ring s).made r (newNo j)) rid (min s.2) (max s.2)
      (n := []) nofun ρ m
    exact List.mem_map.2 ⟨_, List.mem_map.2 ⟨j, by simpa using o, rfl⟩, rfl⟩
  · simp only [stores, store, serve_seq, serve_map, serve_call]
    exact (_root_.map_bind ..).trans (congrArg _ (funext fun _ => Functor.map_map ..))
theorem asked_plain {x : Door L kem} (o : ∀ s ek y, x = .key s ek y → ¬ Keeps y) : asked g (stores F raw x v) = raws F v x := by
  rcases x with ⟨s, ek, x⟩ | _ | ⟨s, _⟩ | _ | _
  · have coin (me : Number) (x : PrfIn kem.CT) : (if me.val < 128 then fun x => call (R := Need.Ans (L := L)) (Need.prf (.held s.2) ((v.ring s).held s.2) x)
        else fun x => call (R := Need.Ans) (Need.prf .hk (v.ring s).hk x)) x = need (coinAt s me) (keyAt (v.ring s) (coinAt s me)) x := by
      by_cases o : me.val < 128 <;> simp only [coinAt, o, if_true, if_false] <;> rfl
    have one {β : Type} (u x) (f : PrfIn.Ans x → β) : asked g ((f <$> need u (keyAt (v.ring s) u) x).serve (supply raw s ek) v) =
        [seen v s u (keyAt (v.ring s) u) x] := by rw [serve_map, asked_map, asked_need]
    rw [stores, asked_map]
    rcases x with ⟨j, x⟩ | ⟨me, fresh, d, view⟩ | ⟨r, me, fresh, k, tid, d⟩ | ⟨r, me, k, tid, got⟩ | ⟨r, me, k, rid, pad⟩ | ⟨ref, x⟩ | ⟨ref, x, t⟩ | _
    · exact one (.held j) (.base x) _
    · simp only [store, coin]; exact one _ (.draw me fresh d view) _
    · simp only [store, coin]
      exact (asked_serve_bind g _ (need _ _ (.capsule me fresh k tid)) ..).trans (by rw [asked_need]; rfl)
    · simp only [store, raws, firsts, reads]
      rcases (v.ring s).sent r k with _ | ⟨c, mine⟩
      · rfl
      refine (asked_serve_bind g _ (need (.sent r k c) mine (half me k tid c got me k)) ..).trans ?_
      rw [eval_need, asked_need]
      refine congrArg (· ++ [_]) (a₂ := [_]) ((asked_serve_bind g _ (need (.got got) (opened .own v s r me k tid got (c, mine)) (half me k tid c got k me)) ..).trans ?_)
      rw [asked_need, quiet_seen quiet_marks]; rfl
    · exact one (.made r k) (.point ..) _
    · cases ref; exacts [one (.held _) (.tag x) _, one (.made ..) (.tag x) _]
    · cases ref; exacts [one (.held _) (.tag x) _, one (.made ..) (.tag x) _]
    · exact (o _ _ _ rfl trivial).elim
  · exact (eval_ask ..).2
  all_goals rfl
/-- The stores on any means whose private values depend on the marks of runs alone. -/
theorem stores_via {Z : Type} {R : Z → Type} (rd : (ρ : Raw L kem) → Prog Z R ρ.Ans) (x : Door L kem) (m : Means L kem R)
    (e : m.wrap = (fun _ _ => kem.encaps) ∧ m.unwrap = (fun v s c => pure (kem.decaps (v.ring s).dk c)) ∧ (∀ k x, m.pub k x = rd (none, k, x)) ∧
      ∀ w h k x, w.inner = v.inner → m.secret w h k x = rd (some h, k, x)) : stores F m x v = (stores F raw x v).via rd := by
  have ask (w : Vault L kem) (i : w.inner = v.inner) (k x) : w.ask m k x = (w.ask raw k x).via rd := by
    rw [Vault.ask, Vault.ask, Common.via_map]
    cases w.shown k x
    · exact congrArg _ ((e.2.2.1 k x).trans (via_call ..).symm)
    · exact congrArg _ ((e.2.2.2 w _ k x i).trans (via_call ..).symm)
  rcases x with ⟨s, ek, x⟩ | _ | _ | _ | _
  · rw [stores, stores, Common.via_map]
    congr 1
    generalize store F s.2 x (v.ring s) = p
    suffices ∀ w : Vault L kem, w.inner = v.inner → p.serve (supply m s ek) w = (p.serve (supply raw s ek) w).via rd from this v rfl
    induction p with
    | ret a => exact fun _ _ => rfl
    | draw q k ih => exact fun w i => congrArg _ (funext fun b => ih b w i)
    | ask y k ih =>
      intro w i
      rcases y with ⟨u, k', x⟩ | _ | _
      · simp only [Prog.serve, supply, Vault.read, ← bind_eq, Common.via_bind]
        split
        · split
          · rw [Common.via_map, e.2.2.2 w _ _ _ i, bind_map_left, bind_map_left]
            exact congrArg₂ _ (via_call ..).symm (funext fun a => ih _ _ (by split <;> exact i))
          · rw [Common.via_map, ask _ (by exact i), Vault.ask, Common.via_map]
            simp only [bind_map_left]
            exact congrArg _ (funext fun a => ih _ _ i)
        · rw [Common.via_map, ask _ i, Vault.ask, Common.via_map]
          simp only [bind_map_left]
          exact congrArg _ (funext fun a => ih _ _ i)
      · simp only [Prog.serve, supply, e.1]; exact ih _ _ i
      · simp only [Prog.serve, supply, e.2.1]; exact ih _ _ i
  · exact ask v rfl ..
  all_goals rfl
variable {F g v s ek}
theorem news_asked (x : Door L kem) : (news F g x v).countP isAsked ≤ if x.asks then 1 else 128 := by
  rcases x with ⟨s, ek, x⟩ | _ | _ | _ | _
  · have a (r : Read kem) : (marks v s r.1 r.2.1 r.2.2).countP isAsked ≤ 1 := by
      unfold marks; (repeat' split) <;> simp [isAsked, List.countP_cons]
    have b (l : List (Read kem)) : (l.flatMap fun r => marks v s r.1 r.2.1 r.2.2).countP isAsked ≤ l.length := by
      induction l with
      | nil => rfl
      | cons r l ih => rw [List.flatMap_cons, List.countP_append, List.length_cons]; have := a r; omega
    have c : (closing g v s ek x).countP isAsked = 0 := by cases x <;> rfl
    rw [news_key, List.countP_append, c, zero_add]
    exact (b _).trans (reads_length ..)
  · exact le_rfl
  · simp only [news]; cases v.origin _ <;> simp [isAsked]
  all_goals exact Nat.zero_le _

end Graupel.Reshare.Moves.Named
