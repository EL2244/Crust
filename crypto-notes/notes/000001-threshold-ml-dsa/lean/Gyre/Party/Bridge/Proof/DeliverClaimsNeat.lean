import Gyre.Party.Bridge.Proof.DeliverDefs
/-! # Plans of the code's tasks: short vectors, single challenges and few openings in a use -/
noncomputable section
namespace Gyre.Party.Bridge
open Common Gyre.Circuit Gyre.Engine Classical Finset
variable {p : Setup} {S α β : Type} {N d : ℕ}

/-! ## Circuits -/
/-- Each round opens at most N values, and the result meets P. -/
def Narrow (N : ℕ) (P : α → Prop) : Circ S α → Prop
  | .ret a => P a
  | .ask r k => r.gates.length + r.plain.length ≤ N ∧ ∀ o, Narrow N P (k o)
/-- At most d rounds. -/
def Shallow : ℕ → Circ S α → Prop
  | _, .ret _ => True
  | 0, .ask .. => False
  | d + 1, .ask _ k => ∀ o, Shallow d (k o)
theorem Narrow.bind {c : Circ S α} {f : α → Circ S β} {P} (h : Narrow N (fun _ => True) c) (hf : ∀ a, Narrow N P (f a)) :
    Narrow N P (c >>= f) := by
  induction c with
  | ret a => exact hf a
  | ask r k ih => exact ⟨h.1, fun o => ih o (h.2 o)⟩
section Circuits
variable [AddCommGroup S] [Module Fq S] [One S]
omit [Module Fq S] [One S] in
theorem narrow_opens {n k : ℕ} {g : ℕ → S × S × S} {v} (h : n + k ≤ N) : Narrow N (fun _ => True) (opens n g k v) :=
  ⟨by simpa using h, fun _ => trivial⟩
omit [AddCommGroup S] [Module Fq S] [One S] in
theorem narrow_orVoid {o : Option α} {f : α → Circ S (Option β)} (h : ∀ a, Narrow N (fun _ => True) (f a)) :
    Narrow N (fun _ => True) (orVoid o f) := by cases o; exacts [trivial, h _]
theorem narrow_products {l : ℕ → S} {g n xy k v} (h : n * 1536 + k ≤ N) : Narrow N (fun _ => True) (products l g n xy k v) :=
  (narrow_opens h).bind fun _ => trivial
theorem narrow_keyPrepare (κ : KeyTape S) : Narrow (2 ^ 24) (fun _ => True) (keyPrepare κ) :=
  (narrow_opens (by norm_num)).bind fun _ => narrow_orVoid fun _ => (narrow_opens (by norm_num)).bind fun _ => narrow_orVoid fun _ => trivial
omit [One S] in
theorem narrow_keyFinish (E) (k : Material S) : Narrow (2 ^ 24) (fun _ => True) (keyFinish E k) :=
  (narrow_opens (by norm_num)).bind fun _ => (narrow_opens (by norm_num)).bind fun _ => trivial
set_option maxRecDepth 8000 in
theorem narrow_prepare (A) (τ : Tape S) : Narrow (2 ^ 18) (fun _ => True) (prepare A τ) := by
  unfold prepare
  iterate 3 refine (narrow_opens (by norm_num)).bind fun _ => narrow_orVoid fun _ => ?_
  refine .bind ?_ fun ⟨_, _⟩ => by exact trivial
  unfold rounding
  iterate 7 refine (narrow_products (by norm_num)).bind fun ⟨_, _⟩ => ?_
  trivial
theorem narrow_finish (H A t) (s1 : Vec 5 S) (r mu) : Narrow (2 ^ 18) (fun _ => True) (finish H A t s1 r mu) := by
  refine (narrow_opens (by norm_num)).bind fun _ => (narrow_opens (by norm_num)).bind fun _ => ?_
  dsimp only
  split_ifs
  · exact (narrow_opens (by norm_num)).bind fun _ => trivial
  · trivial
omit [AddCommGroup S] [Module Fq S] [One S] in
theorem narrow_atLeast {c : Circ S α} (h : Narrow N (fun _ => True) c) (n) : Narrow N (fun _ => True) (Band.Engine.atLeast n c) := by
  induction n generalizing c with
  | zero => exact h
  | succ n ih => cases c; exacts [⟨N.zero_le, fun _ => ih h⟩, ⟨h.1, fun o => ih (h.2 o)⟩]
set_option maxRecDepth 8000 in
theorem narrow_bandPrepare (A τ) : Narrow (S := S) (2 ^ 18) (fun _ => True) (Band.Circuit.prepare A τ) := by
  unfold Band.Circuit.prepare
  refine (narrow_opens (by norm_num)).bind fun _ => narrow_orVoid fun _ => (narrow_opens (by norm_num)).bind fun _ =>
    (narrow_opens (by norm_num)).bind fun _ => narrow_orVoid fun _ => .bind ?_ fun ⟨_, _⟩ => by exact trivial
  unfold rounding
  iterate 7 refine (narrow_products (by norm_num)).bind fun ⟨_, _⟩ => ?_
  trivial
theorem narrow_bandFinish (H A t) (s1 : Vec 5 S) (r mu) : Narrow (2 ^ 18) (fun _ => True) (Band.Circuit.finish H A t s1 r mu) := by
  refine (narrow_opens (by norm_num)).bind fun _ => (narrow_opens (by norm_num)).bind fun _ => ?_
  dsimp only
  split_ifs
  · refine (narrow_opens (by omega)).bind fun _ => ?_
    split_ifs
    · exact (narrow_opens (by norm_num)).bind fun _ => trivial
    · trivial
  · trivial
end Circuits
/-- A circuit with short rounds and at most three joint openings. -/
structure Thin (Γ : Suite) : Prop where
  joint : Γ.joint ≤ 3
  prepare : ∀ A τ, Narrow (S := Fq) (2 ^ 18) (fun _ => True) (Γ.prepare A τ)
  finish : ∀ H A t s1 r mu, Narrow (S := Fq) (2 ^ 18) (fun _ => True) (Γ.finish H A t s1 r mu)
theorem thin_gyre : Thin gyre := ⟨by decide, narrow_prepare, narrow_finish⟩
theorem thin_band : Thin Band.Engine.band := ⟨by decide, narrow_bandPrepare, fun _ _ _ _ _ _ => narrow_atLeast (narrow_bandFinish ..) 3⟩
variable [CommRing S] [Algebra Fq S]
omit [Algebra Fq S] in
theorem length_gatesOf (r : Round S) : (gatesOf r).length = r.gates.length + r.plain.length := by simp [gatesOf]
omit [Algebra Fq S] in
theorem narrow_together {L} (gates : Bool) (n) {cs : List (Circ S α)} (len : cs.length ≤ L) (h : ∀ c ∈ cs, Narrow N (fun _ => True) c) :
    Narrow (L * N) (fun left => ∀ c ∈ left, Narrow N (fun _ => True) c) (together gates n cs) := by
  induction n generalizing cs with
  | zero => exact h
  | succ n ih =>
    have wide (part : Circ S α → List (S × S × S)) (hp : ∀ c ∈ cs, (part c).length ≤ N) : (cs.flatMap part).length ≤ L * N := by
      rw [List.length_flatMap]
      exact (List.sum_le_card_nsmul _ N (by simpa using hp)).trans (by simpa using Nat.mul_le_mul_right N len)
    rw [together]
    split
    · exact h
    refine ⟨?_, fun o => ih (by simpa using len) fun c hc => ?_⟩
    · cases gates <;> simp only [Bool.false_eq_true, if_true, if_false, List.length_nil, List.length_map, zero_add, add_zero] <;>
        exact wide _ fun c hc => by
          cases c
          · exact N.zero_le
          · exact (length_gatesOf _).trans_le (h _ hc).1
    · obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hc
      have := h _ (List.getElem_mem hi)
      generalize cs[i] = c at this
      cases c
      · trivial
      · exact this.2 _
omit [Algebra Fq S] in
theorem shallow_together (gates : Bool) (n) (cs : List (Circ S α)) : Shallow n (together gates n cs) := by
  induction n generalizing cs with
  | zero => trivial
  | succ n ih => rw [together]; split_ifs <;> first | trivial | exact fun _ => ih _

/-! ## Plans -/
/-- Vectors have at most N values, and neither a challenge nor the lock follows a challenge. -/
def Slim (N : ℕ) : Plan S → Prop
  | .sum v k | .show v _ k => v.length ≤ N ∧ ∀ o, Slim N (k o)
  | .tell v k => v.length ≤ N ∧ Slim N k
  | .coin k => ∀ r, ((k r).front.1 ≠ 1 ∧ (k r).front.1 ≠ 5) ∧ Slim N (k r)
  | .echo k | .lock k => Slim N k
  | .ask k => ∀ m, Slim N (k m)
  | _ => True
/-- From the lock l and the number n on, the number of an opening stays at most 3. -/
def Few : Plan S → Bool → ℕ → Prop
  | .show v note k, l, n => shownAt (.show v note k) l n ≤ 3 ∧ ∀ o, Few (k o) l (shownAt (.show v note k) l n)
  | .sum _ k, l, n => ∀ o, Few (k o) l n
  | .coin k, l, n => ∀ r, Few (k r) l n
  | .echo k, l, n | .tell _ k, l, n => Few k l n
  | .lock k, _, n => Few k true n
  | .ask k, l, n => ∀ m, Few (k m) l n
  | _, _, _ => True
/-- Shares go to the coordinator and to the disk after the lock alone (l), and a share is stored right after an opening (b). -/
def Late : Plan S → Bool → Bool → Prop
  | .store .., l, b => l = true ∧ b = true
  | .tell _ k, l, _ => l = true ∧ Late k l false
  | .show _ _ k, l, _ => ∀ o, Late (k o) l true
  | .sum _ k, l, _ => ∀ o, Late (k o) l false
  | .coin k, l, _ => ∀ r, Late (k r) l false
  | .echo k, l, _ => Late k l false
  | .lock k, _, _ => Late k true false
  | .ask k, l, _ => ∀ m, Late (k m) l false
  | .stop, _, _ => True
section Plain
omit [CommRing S] [Algebra Fq S]
theorem ite_of {P : Plan S → Prop} {c : Prop} {_ : Decidable c} {a b : Plan S} (ha : P a) (hb : P b) : P (if c then a else b) := by
  split <;> assumption
theorem slim_byShows {k : α → Plan S} {P} (hk : ∀ a, P a → Slim N (k a)) {c : Circ S α} (h : Narrow N P c) (note) :
    Slim N (byShows k c note) := by
  induction c generalizing note with
  | ret a => exact hk a h
  | ask r c ih => exact ⟨le_of_add_le_right h.1, fun o => ih o (h.2 o) _⟩
theorem few_byShows {k : α → Plan S} (hk : ∀ a n, Few (k a) true n) {c : Circ S α} {d n} (h : Shallow d c) (few : n + d ≤ 3) :
    Few (byShows k c) true n := by
  induction c generalizing d n with
  | ret a => exact hk a n
  | ask r c ih =>
    cases d
    · exact h.elim
    have : shownAt (.show r.plain [] fun o => byShows k (c o)) true n = n + 1 := by simp [shownAt, Plan.front]
    exact ⟨by omega, fun o => ih o (h o) (by omega)⟩
theorem few_noted {k : α → Plan S} (hk : ∀ a n, Few (k a) true n) {c : Circ S α} {d} (h : Shallow d c) (hd : d ≤ 3) {note} (some : note ≠ []) (n) :
    Few (byShows k c note) true n := by
  cases c with
  | ret a => exact hk a n
  | ask r c =>
    have : shownAt (.show r.plain note fun o => byShows k (c o)) true n = 1 := by simp [shownAt, Plan.front, some]
    cases d
    · exact h.elim
    exact ⟨by omega, fun o => few_byShows hk (h o) (by omega)⟩
theorem Late.mono {c : Plan S} {l} (h : Late c l false) (b) : Late c l b := by cases c <;> first | exact h | exact absurd h.2 nofun
theorem late_byShows {k : α → Plan S} (hk : ∀ a, Late (k a) true true) (c : Circ S α) (note) : Late (byShows k c note) true true := by
  induction c generalizing note with
  | ret a => exact hk a
  | ask r c ih => exact fun o => ih o _
theorem late_byShows' {k : α → Plan S} (hk : ∀ a, Late (k a) true false) (c : Circ S α) (note) : Late (byShows k c note) true false := by
  cases c with
  | ret a => exact hk a
  | ask r c => exact fun o => late_byShows (fun a => (hk a).mono _) ..
theorem Late.pre {c : Plan S} {l b} (h : Late c l b) (e : Event p) : ∃ b', Late (c.pre e) l b' ∧ (b' = true → ∃ o, e = .shown o) := by
  cases c <;> cases e <;> first | exact ⟨false, trivial, nofun⟩ | exact ⟨false, h _, nofun⟩ | exact ⟨false, h, nofun⟩ | skip
  · exact ⟨true, h _, fun _ => ⟨_, rfl⟩⟩
  · exact ⟨false, h.2, nofun⟩
theorem Late.arrive {c : Plan S} {l b} (h : Late c l b) (n) : ∃ b', Late (arrive c l n).1 (arrive c l n).2.1 b' := by
  cases c
  case lock => exact ⟨false, by simpa only [Party.arrive, Plan.settle, Bool.or_true, Late] using h⟩
  all_goals exact ⟨b, by simpa only [Party.arrive, Plan.settle, Bool.or_false] using h⟩
theorem Slim.pre {c : Plan S} (h : Slim N c) (e : Event p) : Slim N (c.pre e) := by
  cases c <;> cases e <;> first | trivial | exact h.2 _ | exact h.2 | exact (h _).2 | exact h _
theorem Slim.settle {c : Plan S} (h : Slim N c) : Slim N c.settle.1 := by cases c <;> exact h
theorem Slim.marks {c : Plan S} (h : Slim N c) (V : View p) : Slim N (marks c V).1 := by
  induction V using List.reverseRecOn with
  | nil => exact h
  | append_singleton V e ih => rw [marks_append]; exact (ih.pre e).settle
theorem Few.arrive {c : Plan S} {l n} (h : Few c l n) (hn : n ≤ 3) :
    (arrive c l n).2.2 ≤ 3 ∧ ∀ e : Event p, Few ((arrive c l n).1.pre e) (arrive c l n).2.1 (arrive c l n).2.2 := by
  have here {c : Plan S} {l} (h : Few c l n) : shownAt c l n ≤ 3 ∧ ∀ e : Event p, Few (c.pre e) l (shownAt c l n) := by
    cases c
    case «show» => exact ⟨h.1, fun e => by cases e <;> first | trivial | exact h.2 _⟩
    all_goals exact ⟨hn, fun e => by cases e <;> first | trivial | exact h | exact h _⟩
  cases c
  case lock k => simpa only [Party.arrive, Plan.settle, Bool.or_true] using here (c := k) (l := true) h
  all_goals simpa only [Party.arrive, Plan.settle, Bool.or_false] using here h
end Plain
theorem slim_bySums {k : α → List (Engine.Claim S) → Plan S} {P} (hk : ∀ a cs, P a → Slim N (k a cs)) {c : Circ S α} (h : Narrow N P c) (cs) :
    Slim N (bySums k c cs) := by
  induction c generalizing cs with
  | ret a => exact hk a cs h
  | ask r c ih => exact ⟨by rw [List.length_map, length_gatesOf]; exact h.1, fun o => ih o (h.2 o) _⟩
theorem few_bySums {k : α → List (Engine.Claim S) → Plan S} (hk : ∀ a cs, Few (k a cs) false 0) (c : Circ S α) (cs) :
    Few (bySums k c cs) false 0 := by
  induction c generalizing cs with
  | ret a => exact hk a cs
  | ask r c ih => exact fun o => ih o _
theorem late_bySums {k : α → List (Engine.Claim S) → Plan S} (hk : ∀ a cs, Late (k a cs) false false) (c : Circ S α) (cs) :
    Late (bySums k c cs) false false := by
  induction c generalizing cs with
  | ret a => exact hk a cs
  | ask r c ih => exact fun o => ih o _
/-- What holds after the lock. -/
def Locked (k : Plan S) : Prop := Slim (2 ^ 24) k ∧ Few k true 0 ∧ Late k true false
/-- What holds of the check, if it holds of what follows the lock. -/
def Checked (c : Plan S) : Prop := (c.front.1 ≠ 1 ∧ c.front.1 ≠ 5) ∧ Slim (2 ^ 24) c ∧ Few c false 0 ∧ Late c false false
theorem checked_fold {n m w} {l X Y : ℕ → Ext S} {Z k} (hn : n ≤ 16) (h : ∀ r X Y Z, Checked (k r X Y Z)) : Checked (Engine.fold n m w l X Y Z k) :=
  ⟨⟨nofun, nofun⟩, ⟨by simp only [List.length_flatMap, List.length_ofFn, List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]; omega,
    fun _ _ => ⟨(h ..).1, (h ..).2.1⟩⟩, fun _ _ => (h ..).2.2.1, fun _ _ => (h ..).2.2.2⟩
omit [CommRing S] [Algebra Fq S] in
theorem checked_ends {v : List S} {ok : List Fq → Prop} {_ : ∀ o, Decidable (ok o)} {k : Plan S} (short : v.length ≤ 2 ^ 24)
    (h : Locked k) : Checked (.echo (.show v [] fun o => if ok o then .lock k else .stop)) :=
  ⟨⟨nofun, nofun⟩, ⟨short, fun _ => ite_of (P := Slim _) h.1 trivial⟩,
    ⟨Nat.zero_le _, fun _ => ite_of (P := (Few · false 0)) h.2.1 trivial⟩, fun _ => ite_of (P := (Late · false true)) h.2.2 trivial⟩
theorem checked_folds (τ : ℕ → S) {k : Plan S} (h : Locked k) (i m w X Y Z) :
    Checked (folds τ k i m w X Y Z) := by
  have last : ∀ (X Y : ℕ → Ext S) (Z : Ext S), Checked (Engine.fold 2 1 0 (fun u => Ext.read τ (2880 + 16 * u))
      (fun j => if j = 0 then X 0 else .read τ 2912) (fun j => if j = 0 then Y 0 else .read τ 2928) Z fun r F G E =>
      if r = 0 then .stop else .echo <| .show (List.ofFn (F 0) ++ List.ofFn (G 0) ++ List.ofFn E) [] fun o =>
        if Ext.mul (.read (o.getD · 0) 0) (.read (o.getD · 0) 16) = .read (o.getD · 0) 32 then .lock k else .stop) := by
    intro X Y Z
    refine checked_fold (by norm_num) fun r F G E => ?_
    with_reducible refine ite_of (P := Checked) ?_ (checked_ends ?_ h)
    · exact ⟨⟨nofun, nofun⟩, trivial, trivial, trivial⟩
    · simp only [List.length_append, List.length_ofFn]; norm_num
  induction i generalizing m w X Y Z with
  | zero => rw [folds]; exact last X Y Z; intro _ _ h; cases h
  | succ i ih =>
    match m with
    | m + 2 => rw [folds]; exact checked_fold le_rfl fun r X Y Z => ih _ _ _ _ _
    | 0 => rw [folds]; exact last X Y Z; intro _ _ _ h; cases h
    | 1 => rw [folds]; exact last X Y Z; intro _ _ _ h; cases h
theorem neat_check (τ : ℕ → S) (cs) {k : Plan S} (h : Locked k) :
    Slim (2 ^ 24) (check τ cs k) ∧ Few (check τ cs k) false 0 ∧ Late (check τ cs k) false false := by
  unfold check
  split
  · exact ⟨trivial, trivial, trivial⟩
  · exact ⟨fun _ => ⟨(checked_folds τ h ..).1, (checked_folds τ h ..).2.1⟩, fun _ => (checked_folds τ h ..).2.2.1,
      fun _ => (checked_folds τ h ..).2.2.2⟩
variable {Γ : Suite}
theorem late_spend (H pk t) (s1 : Vec 5 S) (w n m rs) : Late (spend Γ H pk t s1 w n m rs) true false := by
  induction n generalizing m rs with
  | zero => rw [spend] <;> simp [Late]
  | succ n ih =>
    rcases rs with _ | ⟨r, rs⟩
    · rw [spend] <;> simp [Late]
    cases m <;> rw [spend]
    · exact fun _ => ih ..
    refine late_byShows' (fun left => ?_) ..
    split
    · exact ⟨rfl, ih ..⟩
    · exact ih ..
theorem neat_spend (G : Thin Γ) (H pk t) (s1 : Vec 5 Fq) {w} (hw : w < 8) (n m rs) :
    Slim (2 ^ 24) (spend Γ H pk t s1 w n m rs) ∧ ∀ k, Few (spend Γ H pk t s1 w n m rs) true k := by
  induction n generalizing m rs with
  | zero => rw [spend] <;> simp [Slim, Few]
  | succ n ih =>
    rcases rs with _ | ⟨r, rs⟩
    · rw [spend] <;> simp [Slim, Few]
    cases m
    · rw [spend]; exact ⟨fun _ => (ih ..).1, fun k _ => (ih ..).2 k⟩
    rw [spend]
    refine ⟨slim_byShows (fun left all => ?_) (narrow_together (N := 2 ^ 18) (L := 2 ^ 6) false _ (by simp; omega) fun c hc => ?_) _,
      few_noted (fun left k => ?_) (shallow_together ..) G.joint (by simp)⟩
    · split
      · next last _ e => exact ⟨(le_of_add_le_right (all _ (List.mem_of_find?_eq_some e)).1).trans (by norm_num), (ih ..).1⟩
      · exact (ih ..).1
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hc; exact G.finish ..
    · split <;> exact (ih ..).2 k
theorem neat_programIn (G : Thin Γ) (H E n) (s1 : Vec 5 Fq) (τ : ℕ → Fq) {task : Engine.Task p} (h : ∀ a w B, task = .sign a w B → w < 8 ∧ B ≤ 64) :
    Slim (2 ^ 24) (programIn Γ H E n s1 τ task) ∧ Few (programIn Γ H E n s1 τ task) false 0 ∧
      Late (programIn Γ H E n s1 τ task) false false := by
  cases task <;> simp only [programIn] <;> split_ifs <;> try exact ⟨trivial, trivial, trivial⟩
  · have tail (k : Option (Material Fq)) : Locked (k.elim .stop fun k => .echo <| byShows (fun x => .store x.1 x.2 k.s1) (keyFinish E k)) := by
      cases k
      · exact ⟨trivial, trivial, trivial⟩
      · exact ⟨slim_byShows (fun _ _ => by trivial) (narrow_keyFinish ..) [],
          few_byShows (d := 2) (fun _ _ => by trivial) (fun _ _ => by trivial) (by omega), fun _ _ => ⟨rfl, rfl⟩⟩
    exact ⟨slim_bySums (fun k cs _ => (neat_check τ cs (tail k)).1) (narrow_keyPrepare _) _,
      few_bySums (fun k cs => (neat_check τ cs (tail k)).2.1) .., late_bySums (fun k cs => (neat_check τ cs (tail k)).2.2) ..⟩
  · obtain ⟨hw, hB⟩ := h _ _ _ rfl
    have tail (pk t n rs) : Locked (spend Γ H pk t s1 _ n none rs) :=
      ⟨(neat_spend G H pk t s1 hw ..).1, (neat_spend G H pk t s1 hw ..).2 0, late_spend ..⟩
    refine ⟨slim_bySums (fun left cs _ => (neat_check τ cs (tail ..)).1)
      (narrow_together (N := 2 ^ 18) (L := 2 ^ 6) true _ (by simp; omega) fun c hc => ?_) _,
      few_bySums (fun left cs => (neat_check τ cs (tail ..)).2.1) .., late_bySums (fun left cs => (neat_check τ cs (tail ..)).2.2) ..⟩
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hc; exact G.prepare ..

/-- At each node the vector is short and the number of the opening is at most 3, and no challenge follows a challenge. -/
theorem neat_marks (G : Thin Γ) (H E n s1 τ) {task : Engine.Task p} (h : ∀ a w B, task = .sign a w B → w < 8 ∧ B ≤ 64) (V : View p) :
    let y := marks (program Γ H E n s1 τ task) V
    y.1.front.2.1.length ≤ 2 ^ 24 ∧ y.2.2 ≤ 3 ∧ (∀ γ, (advance y (.coin γ : Event p)).1.front.1 ≠ 1) ∧ ∃ b, Late y.1 y.2.1 b := by
  rw [Engine.program_eq]
  obtain ⟨slim, few, late⟩ := neat_programIn G H E n s1 τ h
  have count : (marks (programIn Γ H E n s1 τ task) V).2.2 ≤ 3 ∧ ∀ e : Event p, Few ((marks (programIn Γ H E n s1 τ task) V).1.pre e)
      (marks (programIn Γ H E n s1 τ task) V).2.1 (marks (programIn Γ H E n s1 τ task) V).2.2 := by
    induction V using List.reverseRecOn with
    | nil => simpa only [arrive_programIn, marks, List.foldl_nil] using few.arrive (p := p) (Nat.zero_le _)
    | append_singleton V e ih => rw [marks_append]; exact (ih.2 e).arrive ih.1
  have after : ∃ b, Late (marks (programIn Γ H E n s1 τ task) V).1 (marks (programIn Γ H E n s1 τ task) V).2.1 b := by
    clear count
    induction V using List.reverseRecOn with
    | nil => exact ⟨_, late⟩
    | append_singleton V e ih => rw [marks_append]; exact ih.elim fun _ k => (k.pre e).elim fun _ k => k.1.arrive _
  have := slim.marks V
  refine ⟨?_, count.1, fun γ => ?_, after⟩ <;> generalize marks (programIn Γ H E n s1 τ task) V = y at this <;>
    obtain ⟨c, l, k⟩ := y <;> cases c
  case refine_1.sum | refine_1.show | refine_1.tell => exact this.1
  case refine_2.coin f =>
    have := (this γ).1
    simp only [advance, arrive, Plan.pre]
    generalize f γ = c at this
    cases c <;> first | exact this.1 | exact absurd rfl this.2
  all_goals first | exact Nat.zero_le _ | exact nofun
/-- `Neat` for the circuit `Γ`. -/
def NeatFor (Γ : Suite) (p : Setup) : Prop := ∀ H E n s1 τ (task : Engine.Task p) (V : View p), (∀ a w B, task = .sign a w B → w < 8 ∧ B ≤ 64) →
  let y := marks (program Γ H E n s1 τ task) V
  y.1.front.2.1.length ≤ 2 ^ 24 ∧ y.2.2 ≤ 3 ∧
    (∀ e : Event p, (advance y e).1.front.1 = 7 → (∃ o, e = .shown o) ∧ (y.1.pre e).front.1 = 7 ∧ y.2.1 = true) ∧ (y.1.front.1 = 4 → y.2.1 = true) ∧
    ∀ W : View p, (∀ e ∈ W, ∃ γ, e = .coin γ) →
    (marks (program Γ H E n s1 τ task) (V ++ W)).1.front.1 = 1 → W.length < 60
theorem neatFor (G : Thin Γ) : NeatFor Γ p := fun H E n s1 τ task V h => by
  obtain ⟨a, b, -, _, late⟩ := neat_marks G H E n s1 τ h V
  refine ⟨a, by omega, fun e store => ?_, fun tell => ?_, fun W coins node => ?_⟩
  · obtain ⟨_, k, shown⟩ := late.pre e
    simp only [advance, arrive] at store
    generalize Plan.pre _ e = c at k store
    cases c
    case store => exact ⟨shown k.2, rfl, k.1⟩
    case lock c =>
      cases c
      case store => exact absurd k.2 nofun
      all_goals cases store
    all_goals cases store
  · generalize (marks _ V).1 = c at late tell
    cases c <;> first | exact late.1 | cases tell
  rcases W.eq_nil_or_concat' with rfl | ⟨W, e, rfl⟩
  · simp
  obtain ⟨γ, rfl⟩ := coins e (by simp)
  rw [← List.append_assoc, marks_append] at node
  exact absurd node ((neat_marks G H E n s1 τ h (V ++ W)).2.2.1 γ)
theorem thin_su [Width] : Thin su := by unfold su suiteOf; split; exacts [thin_band, thin_gyre]
theorem neat [Width] : Neat p := neatFor thin_su
theorem neat_band : NeatFor Band.Engine.band p := neatFor thin_band
end Gyre.Party.Bridge
