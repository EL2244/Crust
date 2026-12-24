import MoulinUnaided.Refused.Keyed.Proof.Later
import MoulinUnaided.Proof.Lists.Pace
/-! # A party with lists acts at places of named sessions -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.Requests.Tries
open Common Common.Threshold Common.Channels Moulin Classical Function
open MoulinUnaided.Lists (τ' rounds' State Order run caught turns sends)
open Active.Keyed (Fine any Good At actOk fetched)
open IdealSigner (Oracle)
variable {N : Set (ℕ × Task)} {m₀ m : Machine} {i n : ℕ}

/-! ## A step changes its own run alone -/
def Same (n : ℕ) (m₀ m : Machine) : Prop := ∀ k ≠ n, m.runs k = m₀.runs k
abbrev Stays (n : ℕ) (m₀ : Machine) (p : Machine.Result) : Prop := Fine (fun _ => True) any (fun r => Same n m₀ r.2) p
section
variable (g : Same n m₀ m)
include g
theorem Same.set {r} : Same n m₀ (m.set n r) := fun k e => (update_of_ne e ..).trans (g k e)
theorem Same.given {a} {k : Machine.Result} {p : Party Prop} (h : Stays n m₀ k) (e : p = act (.release a) ∨ p = act (.passes a)) :
    Stays n m₀ (m.given p k) := by
  rcases e with rfl | rfl <;> exact ⟨trivial, fun _ _ => .ite (fun _ => h) fun _ => g⟩
theorem Same.fetch {sid t new} {k : Option Machine → Machine.Result} (no : Stays n m₀ (k none)) (yes : ∀ m', Same n m₀ m' → Stays n m₀ (k (some m'))) :
    Stays n m₀ (m.fetch sid t new >>= k) := ⟨trivial, fun r _ => by
  cases r with
  | none => exact no
  | some f => exact yes _ g⟩
theorem Same.keying (sid t L) : Stays n m₀ (m.keying i n sid t L) := by
  unfold Machine.keying
  dsimp only
  generalize (t matches .keygen _ : Bool) = gen
  split
  · exact ⟨trivial, fun _ _ => g.set⟩
  · exact ⟨trivial, fun _ _ => g.set⟩
  · exact ⟨trivial, fun _ _ => g.set⟩
  · exact g.given g.set (.inl rfl)
  · exact g.given ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => g.set⟩⟩⟩ (.inr rfl)
  · exact ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => g.set⟩⟩⟩
  · split
    · exact g.given ⟨trivial, fun _ _ => .ite (fun _ => g.set (r := none)) fun _ => g⟩ (.inr rfl)
    · exact g.given (g.set (r := none)) (.inr rfl)
  · exact g
theorem Same.join (sid t h b L) : Stays n m₀ (m.join n sid t h b L) := by
  unfold Machine.join
  split
  · exact g.given (g.fetch g fun m' g' => ⟨trivial, fun _ _ => g'.set⟩) (.inr rfl)
  · exact g.given ⟨trivial, fun _ _ => .ite (fun _ => g.set (r := none)) fun _ => g⟩ (.inr rfl)
  · exact g
theorem Same.batch (sid t old x L) : Stays n m₀ (m.batch i n sid t old x L) := by
  unfold Machine.batch
  split
  · exact ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => g.set⟩⟩
  · exact ⟨trivial, fun _ _ => g.set⟩
  · exact g.given g.set (.inl rfl)
  · exact g.given (g.set (r := none)) (.inr rfl)
  · exact g
end
/-- The run has ended, or it is an attempt of the batch `sid`. -/
def Ours (sid : ℕ) (ρ : Option Run) : Prop := ρ = none ∨ ∃ a msg c L, ρ = some (.online sid a msg c L)
def sendsIn (sid : ℕ) : (Oracle ⊕ Ask) ⊕ Act rounds Val F → Prop | .inr (.send a _) => a.1.sid = sid | _ => True
attribute [local irreducible] pick Common.digest Attempt.openV in
theorem online_ours (sid a msg c L) : Fine (sendsIn sid) any (fun r => Same n m r.2 ∧ (Ours sid (m.runs n) → Ours sid (r.2.runs n))) (m.online i n sid a msg c L) := by
  have st {ρ} (h : Ours sid ρ) : Same n m (m.set n ρ) ∧ (Ours sid (m.runs n) → Ours sid ((m.set n ρ).runs n)) :=
    ⟨Same.set fun _ _ => rfl, fun _ => (Lists.set_self ρ).symm ▸ h⟩
  have onl {a msg c L} := st (.inr ⟨a, msg, c, L, rfl⟩)
  have free {β : Type} {p : Party β} (h : p.Calls Many.Tw.isOra 0) : Fine (sendsIn sid) any (fun _ => True) p :=
    Fine.calls h fun x e => by rcases x with (_ | _) | _ <;> first | trivial | cases e
  unfold Machine.online
  rcases m.loaded sid with _ | b
  · exact ⟨fun _ _ => rfl, id⟩
  refine ⟨trivial, fun A _ => ?_⟩
  dsimp only
  split
  · exact ⟨trivial, fun _ _ => ⟨rfl, fun _ _ => onl⟩⟩
  · refine (free (Lists.calls_digest ..)).bind fun mu _ => (free (Lists.calls_openV ..)).bind fun r _ => ?_
    rcases r with _ | ⟨p, v⟩
    exacts [st (.inl rfl), ⟨rfl, fun _ _ => onl⟩]
  · exact ⟨rfl, fun _ _ => onl⟩
  · exact ⟨rfl, fun _ _ => st (.inl rfl)⟩
  · exact ⟨fun _ _ => rfl, id⟩
attribute [local irreducible] pick Common.digest accepts in
theorem stays (x) : Stays n m (m.step i n x) := by
  have g : Same n m m := fun _ _ => rfl
  have onl (m' : Machine) (e : m'.runs = m.runs) (sid a msg c L) : Stays n m (m'.online i n sid a msg c L) :=
    ((online_ours sid a msg c L).weaken fun _ _ => trivial).mono fun _ h k c => (h.1 k c).trans (congrFun e k)
  rcases x with c | x
  · show Stays n m (m.start i n c)
    unfold Machine.start
    split
    · exact g.fetch g fun m' g' => g'.keying ..
    · exact g.set
    · exact .ite (fun _ => g.fetch g fun m' g' => g'.keying ..) fun _ => g
    · rename_i sid old S k
      cases m.stored old with
      | none => exact g
      | some x => exact g.fetch g fun m' g' => g'.batch ..
    · exact .ite (fun _ => onl _ (by rfl) ..) fun _ => g
    · exact g.set
    · exact g
  · simp only [Machine.step]
    split
    · exact g.keying ..
    · exact g.join ..
    · exact g.batch ..
    · exact onl _ rfl ..
    · refine ⟨trivial, fun A _ => Fine.bind (p := Common.digest ..) (Fine.all (fun _ => trivial) _) fun mu _ => Fine.bind (p := pick ..) (Fine.all (fun _ => trivial) _) fun r _ => ?_⟩
      cases r with
      | none => exact g
      | some p => exact Fine.bind (p := assemble ..) (Fine.all (fun _ => trivial) _) fun _ _ => g.set (r := none)
    · exact g

/-! ## The attempts of a round -/
theorem caught_leaves {ok may P} {p : Machine.Result} (h : Fine ok may P p) (hm : ∀ z r, may (.inl (.inl z)) r) (h₁ : ∀ sid t N, may (.inl (.inr (.name sid t N))) ())
    (h₂ : ∀ sid t new, may (.inl (.inr (.fetch sid t new))) none) (h₃ : ∀ y, may (.inr y) (Act.idle (τ := τ) y)) :
    Leaves (fun r => (∃ o, P (o, r.2)) ∧ ∀ y ∈ r.1, ok (.inr y)) (caught p) := by
  rw [Lists.caught_eq]
  refine Fine.ends (ok := fun _ => True) (Fine.map ((Fine.serve (I := fun l => ∀ y ∈ l, ok (.inr y)) (fun x l o J => ?_) h (List.forall_mem_nil _)).mono
    fun r q => ⟨⟨_, q.1⟩, q.2⟩))
  rcases x with (z | _ | _) | y
  exacts [⟨trivial, fun r _ => ⟨hm z r, J⟩⟩, ⟨h₁ .., J⟩, ⟨h₂ .., J⟩, ⟨h₃ y, fun x c => (List.mem_append.1 c).elim (J x) fun c => List.mem_singleton.1 c ▸ o⟩]
theorem leaves_and {Q α : Type} {R : Q → Type} {P P' : α → Prop} {p : Prog Q R α} (h : Leaves P p) (h' : Leaves P' p) : Leaves (fun a => P a ∧ P' a) p :=
  Fine.ends (((Fine.all (ok := fun _ => True) (fun _ => trivial) p).leaves h).leaves h' |>.mono fun _ q => ⟨q.1.2, q.2⟩)
theorem caught_good (g : Good N m) (x) : Leaves (fun r => Good N r.2 ∧ ∀ y ∈ r.1, actOk N (.inr y)) (caught (m.step i n x)) :=
  EngineWire.Apart.leaves_mono (caught_leaves (g.step x) (fun _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ h => absurd rfl h) fun _ => trivial)
    fun _ h => ⟨h.1.elim fun _ => id, h.2⟩
theorem turns_leaves {I : List Slot → Machine → Prop} {ok : Act rounds Val F → Prop} {E : Prop} {step : Slot → Machine → Prog Oracle Oracle.Answer (List (Act rounds Val F) × Machine)}
    (h : ∀ a l m, I (a :: l) m → Leaves (fun r => I l r.2 ∧ (∀ y ∈ r.1, ok y) ∧ (E → ∃ p v, .send p v ∈ r.1)) (step a m)) (l m) (g : I l m) :
    Leaves (fun r => I [] r.2 ∧ (∀ y ∈ r.1, ok y.2) ∧ (E → l ≠ [] → sends r.1 ≠ [])) (turns step l m) := by
  induction l generalizing m with
  | nil => exact ⟨g, nofun, fun _ c => absurd rfl c⟩
  | cons a l ih =>
    refine EngineWire.Apart.leaves_bind (h a l m g) fun r q => EngineWire.Apart.leaves_bind (ih r.2 q.1) fun r' q' => ⟨q'.1, fun y c => ?_, fun e _ => ?_⟩
    · exact (List.mem_append.1 c).elim (fun c => by obtain ⟨z, c', rfl⟩ := List.mem_map.1 c; exact q.2.1 z c') (q'.2.1 y)
    · obtain ⟨p, v, c⟩ := q.2.2 e
      exact List.ne_nil_of_mem (a := (a, p.1, v)) (List.mem_filterMap.2 ⟨(a, .send p v), List.mem_append_left _ (List.mem_map_of_mem c), rfl⟩)
variable (N) in
structure Good' (s : State) : Prop where
  good : Good N s.1
  orders : ∀ n o, s.2 n = some o → ∀ a ∈ o.list, Ours o.sid (s.1.runs (run n a))
/-- The session of a place, with its task. -/
def key (p : rounds'.Pl) : ℕ × Task := p.elim (fun p => (p.sid, p.task)) fun r => (r.order.sid, r.task)
variable (N) in
def At' (a : rounds'.At) : Prop := key a.1 ∈ N ∧ a.2 = (key a.1).2.S
abbrev Call := (Oracle ⊕ Ask) ⊕ Act rounds' rounds'.V F
variable (N) in
def actOk' : Call → Prop | .inr (.send a _) | .inr (.commit a _) => At' N a | _ => True
variable (N) in
def fetched' : (x : Call) → Two (Two Oracle.Answer Ask.Ans) (Act.Ans rounds') x → Prop
  | .inl (.inr (.fetch sid t _)), r => r ≠ none → (sid, t) ∈ N
  | _, _ => True
variable {s : State} (g : Good' N s)
include g
theorem round_fine {o : Order} {x notes} (h : Leaves (fun r => Good N r.2 ∧ (∀ k, (∀ a, k ≠ run n (some a)) → r.2.runs k = s.1.runs k) ∧
      (∀ y ∈ r.1, actOk N (.inr y.2) ∧ sendsIn o.sid (.inr y.2)) ∧ (sends r.1 ≠ [] → ∀ a ∈ o.list, Ours o.sid (r.2.runs (run n a))) ∧
      (sends r.1 = [] → ∀ o', s.2 n = some o' → ∀ a ∈ o'.list, Ours o'.sid (r.2.runs (run n a))))
      (turns (fun a m => caught (m.step i (run n a) (x a))) o.list s.1)) :
    Fine (actOk' N) (fetched' N) (fun r => Good' N r.2) (Lists.round i n s o x notes) := by
  refine Fine.bind (Fine.via (ok := fun _ => True) (may := any) (fun _ _ => by exact ⟨trivial, fun _ _ => trivial⟩) ((Fine.all (fun _ => trivial) _).leaves h)) ?_
  rintro ⟨l, m⟩ ⟨-, gm, fr, ok, yes, no⟩
  have other (n') (e : n' ≠ n) (o') (c : s.2 n' = some o') (a) (ha : a ∈ o'.list) : Ours o'.sid (m.runs (run n' a)) :=
    (fr _ fun _ q => e (Lists.run_inj q).1).symm ▸ g.orders n' o' c a ha
  dsimp only at *
  cases e : sends l with
  | nil => exact ⟨gm, fun n' o' c a ha => if q : n' = n then by subst q; exact no e o' c a ha else other n' q o' c a ha⟩
  | cons y t =>
    obtain ⟨⟨a, z⟩, mz, ez⟩ := List.mem_filterMap.1 (show y ∈ sends l from e ▸ .head _)
    have at' : At' N (.inr ⟨o, (y :: t).map (·.1), y.2.1.task, y.2.1.view.drop o.view.length⟩, y.2.1.task.S) := by
      cases z <;> cases ez
      exact ⟨(congrArg (fun x => (x, _) ∈ N) (ok _ mz).2).mp (ok _ mz).1.1, rfl⟩
    have fin : Good' N (m, update s.2 n (some o)) := ⟨gm, fun n' o' c a ha => if q : n' = n then by
      subst q; cases (update_self ..).symm.trans c; exact yes (e ▸ nofun) a ha else other n' q o' ((update_of_ne q ..).symm.trans c) a ha⟩
    simp only [Lists.placeOf, List.head?_cons, Option.map_some]
    cases Lists.follows l
    exacts [⟨at', fun _ _ => fin⟩, ⟨trivial, fun _ _ => ⟨at', fun _ _ => fin⟩⟩]
theorem aside_fine (x) : Fine (actOk' N) (fetched' N) (fun r => Good' N r.2) (Lists.aside i n s x) := by
  refine Fine.map (Fine.via (fun y o => ?_) (((g.good.step x).leaves (Fine.ends (stays x))).mono fun r q => ⟨q.1, fun n' o c a ha =>
    (congrArg (Ours o.sid) (q.2 (run n' a) fun e => nomatch (Lists.run_inj e).2)).mpr (g.orders n' o c a ha)⟩))
  rcases y with (_ | _ | _) | ⟨a, _⟩ | ⟨a, _⟩ | _ | _ | _
  all_goals first | exact ⟨trivial, fun _ => id⟩ | exact ⟨⟨o.1, congrArg Prod.snd o.2⟩, fun _ _ => trivial⟩
theorem reply_fine {o} (e : s.2 n = some o) (y : Lists.Reply) : Fine (actOk' N) (fetched' N) (fun r => Good' N r.2)
    (Lists.round i n s { o with view := y :: o.view } (fun a => .inr (y.at a)) []) := by
  refine round_fine g (EngineWire.Apart.leaves_mono (turns_leaves (E := False) (I := fun l m => (∀ a ∈ l, a ∈ o.list) ∧ Good N m ∧
    (∀ k, (∀ a, k ≠ run n (some a)) → m.runs k = s.1.runs k) ∧ ∀ a ∈ o.list, Ours o.sid (m.runs (run n a)))
    (ok := fun y => actOk N (.inr y) ∧ sendsIn o.sid (.inr y)) (fun a l m ⟨sub, gm, fr, us⟩ => ?_) o.list s.1 ⟨fun _ => id, g.good, fun _ _ => rfl, g.orders n o e⟩)
    fun r q => ⟨q.1.2.1, q.1.2.2.1, q.2.1, fun _ => q.1.2.2.2, fun _ o' c => by cases e.symm.trans c; exact q.1.2.2.2⟩)
  have mine : Leaves (fun r => (Same (run n a) m r.2 ∧ Ours o.sid (r.2.runs (run n a))) ∧ ∀ y ∈ r.1, sendsIn o.sid (.inr y)) (caught (m.step i (run n a) (.inr (y.at a)))) := by
    have u := us a (sub a (.head _))
    rcases id u with c | ⟨_, _, _, _, c⟩ <;> simp only [Machine.step, c]
    · exact ⟨⟨fun _ _ => rfl, u⟩, nofun⟩
    · exact EngineWire.Apart.leaves_mono (caught_leaves (online_ours ..) (fun _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => trivial) fun _ => trivial)
        fun r q => ⟨q.1.elim fun _ q => ⟨q.1, q.2 u⟩, q.2⟩
  refine EngineWire.Apart.leaves_mono (leaves_and (caught_good gm _) mine) fun r q => ⟨⟨fun b c => sub b (.tail _ c), q.1.1,
    fun k c => (q.2.1.1 k (c a)).trans (fr k c), fun b c => ?_⟩, fun y c => ⟨q.1.2 y c, q.2.2 y c⟩, nofun⟩
  by_cases z : b = a
  exacts [z ▸ q.2.1.2, (q.2.1.1 _ fun w => z (Option.some.inj (Lists.run_inj w).2)).symm ▸ us b c]
theorem sign_fine {h S msg sid l} (once : l.Nodup) (fresh : ∀ a ∈ l, (sid, a) ∉ s.1.spent) {notes} : Fine (actOk' N) (fetched' N) (fun r => Good' N r.2)
    (Lists.round i n s ⟨sid, l, once, msg, []⟩ (fun a => .inl (.sign ⟨h, S, msg, .attempt sid a⟩)) notes) := by
  let Go := ∃ b ∈ s.1.loaded sid, b.hold = h ∧ b.task.S = S
  refine round_fine g (EngineWire.Apart.leaves_mono (turns_leaves (E := Go) (I := fun t m => t.Nodup ∧ (∀ a ∈ t, (sid, a) ∉ m.spent) ∧ m.loaded = s.1.loaded ∧ Good N m ∧
    (∀ k, (∀ a, k ≠ run n (some a)) → m.runs k = s.1.runs k) ∧ (Go → ∀ a ∈ l, a ∉ t → Ours sid (m.runs (run n a))) ∧ (¬ Go ∨ l = [] → m.runs = s.1.runs) ∧ ∀ a ∈ t, a ∈ l)
    (ok := fun y => (actOk N (.inr y) ∧ sendsIn sid (.inr y)) ∧ Go) (fun a t m ⟨nd, fs, ld, gm, fr, us, st, sub⟩ => ?_) l s.1
    ⟨once, fresh, rfl, g.good, fun _ _ => rfl, fun _ _ c d => absurd c d, fun _ => rfl, fun _ => id⟩) fun r ⟨⟨_, _, _, gm, fr, us, st, _⟩, ok, ne⟩ =>
      ⟨gm, fr, fun y c => (ok y c).1, fun c a ha => us ?_ a ha nofun, fun c o' e a ha => (st ?_).symm ▸ g.orders n o' e a ha⟩)
  · have good := caught_good (i := i) (n := run n a) gm (.inl (.sign ⟨h, S, msg, .attempt sid a⟩))
    simp only [Machine.step, Machine.start] at good ⊢
    by_cases go : Go
    swap
    · rw [if_neg fun c => go (by have := c.1; rwa [ld] at this)]
      exact ⟨⟨nd.of_cons, fun b c => fs b (.tail _ c), ld, gm, fr, fun c => absurd c go, st, fun b c => sub b (.tail _ c)⟩, nofun, fun c => absurd c go⟩
    rw [if_pos ⟨by rw [ld]; exact go, fs a (.head _)⟩] at good ⊢
    obtain ⟨b, lb, -⟩ := id go
    rw [Lists.caught_eq] at good ⊢; unfold Machine.online at good ⊢
    rw [show Machine.loaded _ sid = some b from (congrFun ld sid).trans lb] at good ⊢
    refine fun A => ⟨⟨nd.of_cons, fun c hc q => q.elim (fun q => (List.nodup_cons.1 nd).1 ((Prod.mk.inj q).2 ▸ hc)) (fs c (.tail _ hc)), ld, (good A).1,
      fun k c => (update_of_ne (c a) ..).trans (fr k c), fun _ c hc q => ?_, fun c => (Or.elim c (absurd go) fun c => List.ne_nil_of_mem (sub a (.head _)) c).elim,
      fun b c => sub b (.tail _ c)⟩, fun y c => ⟨⟨(good A).2 y c, ?_⟩, go⟩, fun _ => ⟨_, _, .tail _ (.head _)⟩⟩
    · by_cases z : c = a
      · subst z; exact .inr ⟨_, _, _, _, update_self ..⟩
      · exact (congrArg (Ours sid) (update_of_ne (fun w => z (Option.some.inj (Lists.run_inj w).2)) _ m.runs)).mpr (us go c hc fun w => (List.mem_cons.1 w).elim z q)
    · rcases c with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩
      exacts [trivial, rfl]
  · obtain ⟨y, c⟩ := List.exists_mem_of_ne_nil _ c
    obtain ⟨z, c, -⟩ := List.mem_filterMap.1 c
    exact (ok z c).2
  · exact (Classical.em Go).elim (fun go => .inr (by_contra fun q => ne go q c)) .inl
theorem step_fine (x) : Fine (actOk' N) (fetched' N) (fun r => Good' N r.2) (Lists.step i n s x) := by
  unfold Lists.step
  split
  · split_ifs with ok; exacts [sign_fine g ok.1 ok.2, g]
  · rename_i c _; cases Lists.plain c; exacts [g, aside_fine g _]
  · exact aside_fine g _
  · rcases e : s.2 n with _ | o; exacts [g, reply_fine g e _]
end MoulinUnaided.Requests.Tries
