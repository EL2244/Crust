import NunatakCores.Wire.Witness.Follow
import NunatakCores.Entries.Witness.Reach
/-! # With all entries, a network that adds the messages up gets all that the ideal steps give -/
noncomputable section
namespace NunatakCores.Wire.Witness
open Classical Finset Function Common Common.KeyOnly All Entries
open scoped ENNReal
variable {p : Profile} {Γ : Parties} {R : Rings Γ} {e : Extra Γ} {C' : Finset Γ.Party} {Q : ℕ} {g : Bytes → Out} {key : Key} {ε : ℝ} {α : Type}
variable {k : Γ.Party → R.Keys} {s : Base p Γ} {L : Links p R} {M : Entries.Notes p Γ} {B : Book p Γ} {W : Side p Γ}

/-- A sum of the last step, read in `[-32 T, M - 32 T)`. -/
def readAll (y : Vec 5 (ZMod R.modulus)) : Vec 5 ℤ := fun i => (y i + (32 * Γ.T : ℕ)).val - (32 * Γ.T : ℕ)
def tell (x : Entries.Move p Γ) (N : Named R := {}) : All.Player p R (All.Move.Shows (x, N)) := call (R := Two (fun _ => Out) All.Move.Shows) (.inr (x, N))
def passAll : (x : Entries.Move p Γ) → Book p Γ × Sums p R → All.Player p R (x.Reply × Book p Γ × Sums p R)
  | .old (.act n (.finish i j ψ)) st, (B, S) => match waits B (n, i) j, B.requests[n]? with
    | some v, some r => if (∀ l ∈ Γ.honest r.crew, B.opens (n, i) p.slots l = some v) ∧ (v.top, v.low, ψ) = B.truth (n, i) then
        (fun o => let S := added S o.1.2
          (o.1.1.map fun _ => if Passes p ψ ∧ ∀ l ∈ Γ.honest r.crew, l ∈ o.2.sent (n, i) then some (readAll (S (.release (n, i) v ψ))) else none, o.2, S)) <$>
          tell (.old (.act n (.finish i j ψ)) st) { reply := (S (.nonce (n, i) v)).2 j }
      else pure (none, B, S)
    | _, _ => pure (none, B, S)
  | x, (_, S) => (fun o => (o.1.1, o.2, added S o.1.2)) <$> tell x
def passesAll : (x : Bytes ⊕ Entries.Move p Γ) → Book p Γ × Sums p R → All.Player p R (Two (fun _ => Out) Entries.Move.Reply x × Book p Γ × Sums p R)
  | .inl x, t => (·, t) <$> call (R := Two (fun _ => Out) All.Move.Shows) (.inl x)
  | .inr x, t => passAll x t
variable (R) in
/-- A network of `Entries.Statement` as a player on messages. -/
def followAll (A : Entries.Network p Γ α) : All.Player p R α := Prod.fst <$> A.serve passesAll ({}, 0)

/-! ## The values of the other signers stay -/
variable (M B W) in
structure Sided : Prop where
  full : ∀ a r, B.rounds a ≠ none → B.At a.1 r → M.ins a = Γ.honest r.crew
  short : ∀ a j, Short (W.masks a j)
theorem leaves_bind {Z β γ : Type} {V : Z → Type} {P : β → Prop} {P' : γ → Prop} {c : Prog Z V β} {f : β → Prog Z V γ} (h : Leaves P c)
    (hf : ∀ b, P b → Leaves P' (f b)) : Leaves P' (c >>= f) := by
  induction c with
  | ret a => exact hf a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
theorem act_same (n) (y : Act p Γ) (hy : match y with | .nonce .. | .enter .. | .showNonce _ | .showBlock _ | .showAttempt _ => True | _ => False) :
    Leaves (fun o => o.2.requests = B.requests ∧ o.2.rounds = B.rounds) (act Q n y B) := by
  simp only [act, Book.step]; split
  · cases y <;> first | exact hy.elim | (simp only [Book.act]; split_ifs; exacts [fun o => by cases o <;> exact ⟨rfl, rfl⟩, ⟨rfl, rfl⟩])
  · exact ⟨rfl, rfl⟩
/-- What a step writes beside the book. -/
def Wrote (B : Book p Γ) (W : Side p Γ) (n : ℕ) (x : Step p Γ) (B' : Book p Γ) (W' : Side p Γ) : Prop := B'.requests = B.requests ∧
  (∀ a, (∀ ρ v, x ≠ .round a.2 ρ v) ∨ a.1 ≠ n → B'.rounds a = B.rounds a) ∧ (∀ m, (∀ v u, x ≠ .nonce m.2 v u) ∨ m.1 ≠ n → W'.bits m = W.bits m) ∧
  ((∀ i j T g, x ≠ .enter i j T g) → W'.masks = W.masks) ∧ ∀ a, (∀ j T g, x ≠ .enter a.2 j T g) ∨ a.1 ≠ n → W'.masks a = W.masks a
theorem mimic_wrote (n r A) (x : Step p Γ) : Leaves (fun o => Wrote B W n x o.2.1 o.2.2) (mimic e Q n r A M x (B, W)) := by
  have same {x B' W'} (h : B'.requests = B.requests ∧ B'.rounds = B.rounds) (b : Side.bits W' = W.bits) (m : W'.masks = W.masks) : Wrote B W n x B' W' :=
    ⟨h.1, fun _ _ => congrFun h.2 _, fun _ _ => congrFun b _, fun _ => m, fun _ _ => congrFun m _⟩
  have bare {x} (i) : Leaves (fun o => Wrote B W n x o.1 o.2) (Entries.bare Q n r i (B, W)) :=
    leaves_bind (act_same n _ trivial) (by rintro ⟨_ | _, _⟩ h <;> exact same h rfl rfl)
  have fetch {x y alone} (h : Leaves (fun o => Wrote B W n x o.1 o.2) alone) : Leaves (fun o => Wrote B W n x o.1 o.2) (fetch Q n r y alone (B, W)) := by
    unfold Entries.fetch; split_ifs
    exacts [same ⟨rfl, rfl⟩ rfl rfl, bare _, h]
  cases x with
  | nonce i =>
    refine leaves_bind (P := fun _ => True) (fun _ => trivial) fun u _ => leaves_bind (act_same n _ trivial) fun o h => ⟨h.1, fun _ _ => congrFun h.2 _, fun m z => update_of_ne ?_ .., fun _ => rfl, fun _ _ => rfl⟩
    rintro rfl; exact z.elim (· _ _ rfl) (· rfl)
  | start => exact fun _ => same ⟨rfl, rfl⟩ rfl rfl
  | enter i j =>
    simp only [mimic]; split_ifs
    iterate 2
      · refine leaves_bind (P := fun _ => True) (fun _ => trivial) fun D _ => leaves_bind (P := fun o => o.2.requests = B.requests ∧ o.2.rounds = B.rounds) ?_
          fun o h => same h rfl rfl
        unfold Entries.hidden; split_ifs
        exacts [fun _ => ⟨rfl, rfl⟩, act_same n (.enter ..) trivial]
    all_goals
      refine fun m d => ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, fun z => absurd rfl (z _ _ _ _), fun a z => update_of_ne ?_ ..⟩
      rintro rfl; exact z.elim (· _ _ _ rfl) (· rfl)
  | round i =>
    refine leaves_bind (P := fun o => o.2.requests = B.requests ∧ ∀ a, a ≠ (n, i) → o.2.rounds a = B.rounds a) ?_ fun o h =>
      ⟨h.1, fun a z => h.2 a (by rintro rfl; exact z.elim (· _ _ rfl) (· rfl)), fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
    simp only [act, Book.step]; split
    · simp only [Book.act]; split_ifs; exacts [⟨rfl, fun _ z => update_of_ne z ..⟩, ⟨rfl, fun _ _ => rfl⟩]
    · exact ⟨rfl, fun _ _ => rfl⟩
  | showNonce | showBlock =>
    exact leaves_bind (fetch (leaves_bind (act_same n _ trivial) (by rintro ⟨_ | _, _⟩ h <;> exact same h rfl rfl))) fun _ => id
  | showDither =>
    refine leaves_bind (P := fun o => Wrote B W n _ o.1 o.2) ?_ fun _ => id
    split_ifs
    exacts [same ⟨rfl, rfl⟩ rfl rfl, bare _, fun _ => same ⟨rfl, rfl⟩ rfl rfl]
theorem step_sided {s V} (i : Inv Q g key B s V) (h : Sided M B W) {n x o} (ho : o ∈ (run Q g key (Entries.relay e Q (.step n x) (M, B, W)) s V).support) :
    Sided o.1.2.1 o.1.2.2.1 o.1.2.2.2 ∧ o.1.2.2.1.requests = B.requests ∧
      ∀ a r j, B.rounds a ≠ none → B.At a.1 r → mine o.1.2.2.2.masks o.1.2.2.2.bits r a j = mine W.masks W.bits r a j := by
  simp only [Entries.relay] at ho
  split at ho
  next pk r _ hr =>
    split_ifs at ho with ad
    swap; · rw [(PMF.mem_support_pure_iff _ _).1 ho]; exact ⟨h, rfl, fun _ _ _ _ _ => rfl⟩
    rw [run_map] at ho
    replace ho := (PMF.mem_support_map_iff _ _ _).1 ho
    obtain ⟨⟨⟨y, B', W'⟩, u⟩, ho, rfl⟩ := ho
    obtain ⟨w1, w2, w3, w4, w5⟩ : Wrote B W n x B' W' := leaves_fixed (leaves_serve (mimic_wrote (e := e) (Q := Q) (M := M) (B := B) (W := W) n r pk.1.2 x) _ _) _ ((y, B', W'), u) ho
    have shut (a r') (z : B.rounds a ≠ none) (hr' : B.At a.1 r') : (∀ j T g, x ≠ .enter a.2 j T g) ∨ a.1 ≠ n := by
      by_contra c; push Not at c
      obtain ⟨⟨j, T, g, rfl⟩, rfl⟩ := c
      cases hr'.unique hr
      simpa [h.full a r z hr'] using ad.2.1
    have ins (a) (z : (∀ j T g, x ≠ .enter a.2 j T g) ∨ a.1 ≠ n) : (y.elim M (M.note n x)).ins a = M.ins a := by
      cases y with
      | none => rfl
      | some y => cases x <;> first | rfl | exact update_of_ne (by rintro rfl; exact z.elim (· _ _ _ rfl) (· rfl)) ..
    refine ⟨⟨fun a r' z hr' => ?_, fun a j => ?_⟩, w1, fun a r' j z hr' => ?_⟩
    · replace hr' : B.At a.1 r' := (congrArg (·[a.1]?) w1).symm.trans hr'
      by_cases c : (∀ ρ v, x ≠ .round a.2 ρ v) ∨ a.1 ≠ n
      · rw [w2 a c] at z; exact (ins a (shut a r' z hr')).trans (h.full a r' z hr')
      · push Not at c
        obtain ⟨⟨ρ, v, rfl⟩, rfl⟩ := c
        cases hr'.unique hr
        exact (ins a (.inl nofun)).trans ad.2.2.1
    · by_cases c : ∀ i j T g, x ≠ .enter i j T g
      · exact w4 c ▸ h.short a j
      push Not at c
      obtain ⟨i', j', T, g', rfl⟩ := c
      simp only [mimic] at ho
      by_cases z : j' = Γ.hidden r.crew
      · simp only [if_pos z, run_seq, run_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at ho
        obtain ⟨_, -, _, -, ⟨⟩⟩ := ho; exact h.short a j
      · simp only [if_neg z, run_seq, run_pure, run_sample, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, PMF.mem_support_map_iff] at ho
        obtain ⟨_, ⟨m, hm, rfl⟩, _, -, ⟨⟩⟩ := ho
        simp only [update_apply]; split_ifs
        · simp only [update_apply]; split_ifs; exacts [Stock.key_short hm, h.short _ _]
        · exact h.short _ _
    · obtain ⟨r'', x1, x2, -, x3⟩ := i.sound.entered a (by
        obtain ⟨⟨ρ, v⟩, c⟩ := Option.ne_none_iff_exists'.1 z
        rcases (i.sound.rounds a ρ v c).2 with c | c <;> simp [c])
      cases hr'.unique x1
      rw [mine, mine, w5 a (shut a r' z hr'), w3]
      by_contra c; push Not at c
      obtain ⟨⟨v, u, rfl⟩, c⟩ := c
      exact ad.2.2 (by rw [← c]; exact x3 _ ⟨x2, .inl rfl⟩)
  next => rw [(PMF.mem_support_pure_iff _ _).1 ho]; exact ⟨h, rfl, fun _ _ _ _ _ => rfl⟩

/-! ## The sums hold the releases of the other signers -/
def owed (W : Side p Γ) (B : Book p Γ) (L : Links p R) : Sums p R
  | l@(.release a ..) => B.requests[a.1]?.elim 0 fun r => ∑ j ∈ (L.who l).erase (Γ.hidden r.crew), fun i => (mine W.masks W.bits r a j i : ZMod R.modulus)
  | _ => 0
def bump (d : Vec 5 (ZMod R.modulus)) : Option (Message p R) → Option (Message p R)
  | some ⟨.release a v ψ, y⟩ => some ⟨.release a v ψ, y + d⟩
  | m => m
theorem post_rest {r} (a v ψ) (hr : s.1.At a.1 r) (ρ z j) : postOn Links.send C' key k { reply := ρ, rest := z } s L j (.release a v ψ) =
    (postOn Links.send C' key k { reply := ρ } s L j (.release a v ψ)).map fun m =>
      (bump (if j = Γ.hidden r.crew then 0 else fun i => (z i : ZMod R.modulus)) m.1, m.2) := by
  simp only [postOn, show s.1.requests[(Label.release (p := p) a v ψ).attempt.1]? = _ from hr, Option.elim, Links.send]
  by_cases new : j ∈ Γ.honest r.crew \ L.who (.release a v ψ)
  · simp only [if_pos new, PMF.map_comp, comp_def, bump, Label.shown, Label.keep]
    refine congrArg (PMF.map · _) (funext fun u => ?_)
    congr 3
    funext i; simp only [term, Pi.add_apply]; split_ifs <;> simp [add_comm]
  · simp only [if_neg new, PMF.pure_map, bump]
theorem post_who {N : Named R} {j} {l : Label p} {m} (hm : m ∈ (postOn Links.send C' key k N s L j l).support) : m.1 = none ∧ m.2.who = L.who ∨
    ∃ y, m.1 = some ⟨l, y⟩ ∧ j ∉ L.who l ∧ m.2.who = update L.who l (insert j (L.who l)) := by
  simp only [postOn] at hm
  rcases z : s.1.requests[l.attempt.1]? with _ | r <;> simp only [z, Option.elim, Links.send] at hm
  · rw [(PMF.mem_support_pure_iff _ _).1 hm]; exact .inl ⟨rfl, rfl⟩
  split_ifs at hm with new
  · obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hm; exact .inr ⟨_, rfl, (mem_sdiff.1 new).2, rfl⟩
  · rw [(PMF.mem_support_pure_iff _ _).1 hm]; exact .inl ⟨rfl, rfl⟩
theorem added_add (S Z : Sums p R) (m) : added (S + Z) m = added S m + Z := by
  rcases m with _ | ⟨l, y⟩
  · rfl
  funext l'
  by_cases z : l' = l
  · subst z; simp only [added, update_self, Pi.add_apply]; abel
  · simp only [added, update_of_ne z, Pi.add_apply]
theorem owed_congr (f : Fine Q g key s) (nt : Noted s.1 (⟨L.who, 0⟩ : Notes p R)) {B' W'} {L' : Links p R} (rq : ∀ n r, s.1.At n r → Book.At B' n r)
    (who : ∀ a v ψ, L'.who (.release a v ψ) = L.who (.release a v ψ))
    (same : ∀ a r j, s.1.rounds a ≠ none → s.1.At a.1 r → mine (Side.masks W') W'.bits r a j = mine W.masks W.bits r a j) : owed W' B' L' = owed W s.1 L := by
  funext l
  cases l with
  | release a v ψ =>
    rcases (L.who (.release a v ψ)).eq_empty_or_nonempty with z | ⟨i, hi⟩
    · simp only [owed, who, z, erase_empty, sum_empty]
      cases B'.requests[a.1]? <;> cases s.1.requests[a.1]? <;> rfl
    · obtain ⟨r, hr, -⟩ := (nt _ i hi).crew f
      simp only [owed, who, show B'.requests[a.1]? = _ from rq _ _ hr, show s.1.requests[a.1]? = _ from hr, Option.elim,
        same a r _ (f.rounded _ _ ((nt _ i hi).top f)) hr]
  | _ => rfl
theorem readAll_cast (big : 72 * Γ.T ≤ R.modulus) {z : Vec 5 ℤ} (h : ∀ i, -(32 * Γ.T : ℤ) ≤ z i ∧ z i < 40 * Γ.T) :
    readAll (R := R) (fun i => (z i : ZMod R.modulus)) = z := by
  funext i
  have a := h i
  have e : ((z i : ZMod R.modulus) + (32 * Γ.T : ℕ)) = ((z i + 32 * Γ.T).toNat : ℕ) := by
    rw [← Int.cast_natCast (z i + _).toNat, Int.toNat_of_nonneg (by omega)]; push_cast; rfl
  simp only [readAll, e]
  rw [ZMod.val_natCast_of_lt (by omega), Int.toNat_of_nonneg (by omega)]; push_cast; ring

/-! ## The run -/
theorem via_map {β γ β' γ' δ : Type} {X : PMF β} {D : PMF δ} {T : δ → γ} {T' : δ → γ'} {f : β → β'} {Rel : β → γ → Prop} {Rel' : β' → γ' → Prop}
    (al : Coupled Rel 1 0 X (D.map T)) (h : ∀ o ∈ X.support, ∀ b ∈ D.support, Rel o (T b) → Rel' (f o) (T' b)) : Coupled Rel' 1 0 (X.map f) (D.map T') := by
  rw [← PMF.map_id X] at al
  have := coupled_support al.of_map (P := (· ∈ D.support)) fun _ => id
  refine .map fun F F' one le => ?_
  rw [mean_congr X (g' := fun x => if x ∈ X.support then F x else 0) fun x hx => (if_pos hx).symm]
  exact this _ F' (fun x => by split_ifs; exacts [one x, zero_le]) fun x y r => by split_ifs with z; exacts [le x y (h x z y r.2 r.1), zero_le]
/-- The calls that may send. -/
def loud (y : Bytes ⊕ Wire.Move p R) : ℕ :=
  if (∃ x, y = .inl x) ∨ ∃ x, y = .inr (x, {}) ∧ ¬ Wire.Finishes x ∧ ∀ B o, sends B x o = none then 0 else 1
theorem pass_other {x : Call p Γ} (no : ¬ Wire.Finishes x) (S : Sums p R) : pass x (B, S) = (fun o => (o.1.1, o.2, added S o.1.2)) <$> ask (R := R) x := by
  cases x with
  | act n y => cases y <;> first | rfl | exact (no trivial).elim
  | _ => rfl
theorem quiet_run (G : Given R C' ε) (big : 72 ≤ R.modulus) {S} {c : Wire.Player p R α} (hc : MoulinCores.Costs loud c 0) (h : Along C' Q g key k s ((s.1, S), s, L)) :
    ∀ r ∈ (lawWith (wire C' Q g key k) c (s, L)).support, Along C' Q g key k r.2.1 ((r.2.1.1, S), r.2.1, L) := by
  induction c generalizing s with
  | ret a => intro r hr; rwa [(PMF.mem_support_pure_iff _ _).1 hr]
  | draw l f ih => intro r hr; obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (hc b hb) h r hr
  | ask y f ih =>
    intro r hr
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain ⟨x, rfl⟩ | ⟨x, rfl, no, q⟩ : (∃ x, y = .inl x) ∨ ∃ x, y = .inr (x, {}) ∧ ¬ Wire.Finishes x ∧ ∀ B o, sends B x o = none :=
      by_contra fun z => by simpa only [loud, if_neg z, Nat.le_zero, one_ne_zero] using hc.1
    · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hb
      exact ih _ (by simpa using hc.2 _) h r hr
    · have e : wire C' Q g key k (.inr (x, {})) (s, L) = (base Q g key x s).map fun o => (((o.1, none), o.2.1), o.2, L) := by
        simp only [wire, shown, moveOn_other no, otherOn, q, Option.elim, PMF.pure_map, PMF.map_bind]; rfl
      rw [e] at hb
      obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hb
      obtain ⟨r', hr', -, al⟩ := coupled_some (along G big (.inr x) s _ h) ho
      simp only [under, passes, pass_other no, lawWith_map, ask, lawWith_call, e, PMF.map_comp] at hr'
      obtain ⟨o', -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr'
      obtain e' : o'.2 = o.2 := al.same
      exact ih _ (by simpa using hc.2 _) (by simpa only [comp_def, added, e'] using al) r hr

variable (C' Q g key k) in
def AlongAll (t : (Entries.Notes p Γ × Book p Γ × Side p Γ) × Seen p × Vault p)
    (u : (Book p Γ × Sums p R) × (Entries.Notes p Γ × Book p Γ × Side p Γ) × Base p Γ × Links p R) : Prop :=
  u.2.1 = t.1 ∧ u.1.1 = plain t.1.2.1 ∧ Sided t.1.1 t.1.2.1 t.1.2.2 ∧ ∃ S, u.1.2 = S + owed t.1.2.2 t.1.2.1 u.2.2.2 ∧
    Along C' Q g key k (t.1.2.1, t.2) ((t.1.2.1, S), u.2.2)
theorem old_sided {s V} (f : Fine Q g key (B, s, V)) (sd : Sided M B W) {x} (st : Stays x) {o} (ho : o ∈ (base Q g key x (B, s, V)).support) : Sided M o.2.1 W := by
  have gr := leaves_fixed (leaves_serve (grows_step (Q := Q) st B) _ _) _ _ (mem_base ho)
  refine ⟨fun a r z hr => ?_, sd.short⟩
  replace z : B.rounds a ≠ none := gr.rounds ▸ z
  obtain ⟨r', hr', -⟩ := f.inv.sound.entered a fun y => f.numbered z ((f.inv.linked.number _).2 y)
  cases (gr.requests _ _ hr').unique hr
  exact sd.full a r z hr'
set_option maxRecDepth 8000 in
theorem along_other (G : Given R C' ε) (big : 72 * Γ.T ≤ R.modulus) {s V S} {x} (st : Stays x) (no : ¬ Wire.Finishes x) (sd : Sided M B W) (al : Along C' Q g key k (B, s, V) ((B, S), (B, s, V), L)) :
    Coupled (fun r r' => r.1 = r'.1 ∧ AlongAll C' Q g key k r.2 r'.2) 1 0
      ((base Q g key x (B, s, V)).map fun o => (complete B W x o.1, (M, o.2.1, W), o.2.2))
      (under (under (wire C' Q g key k) (outer' e Q)) passesAll (.inr (.old x st)) ((plain B, S + owed W B L), (M, B, W), (B, s, V), L)) := by
  have f := al.fine
  have one := along G (by have := G.ok.size.1; omega) (.inr x) (B, s, V) _ al
  have pa : passAll (.old x st) (plain B, S + owed W B L) = (fun o => (o.1.1, o.2, added (S + owed W B L) o.1.2)) <$> tell (R := R) (.old x st) := by
    cases x with
    | act n y => cases y <;> first | rfl | exact (no trivial).elim
    | _ => rfl
  have same : (∀ o, complete B W x o = o) ∧ All.relay e Q (.old x st, ({} : Named R)) (M, B, W) = (fun o => (o.1, M, o.2, W)) <$> ask x := by
    cases x with
    | act n y => cases y <;> first | exact ⟨fun _ => rfl, rfl⟩ | exact (no trivial).elim
    | _ => exact ⟨fun _ => rfl, rfl⟩
  simp only [plainly, under, passes, pass_other no, lawWith_map, ask, lawWith_call, PMF.map_comp] at one
  simp only [under, passesAll, pa, tell, outer', All.outer, same.2, ask, lawWith_map, lawWith_call, PMF.map_comp]
  refine via_map one fun o ho b hb ⟨e₁, a⟩ => ?_
  replace hb := (PMF.mem_support_map_iff _ _ _).1 hb
  obtain ⟨b, hb, rfl⟩ := hb
  obtain e₂ : b.2.1 = o.2 := a.same
  refine ⟨(same.1 _).trans e₁, by simp only [comp_def, e₂], by simp only [comp_def, All.up, e₂], old_sided f sd st ho, added S b.1.2, ?_, by simpa only [comp_def, e₂] using a⟩
  refine (added_add ..).trans (congrArg _ (owed_congr (s := (B, s, V)) f al.adds.noted (base_requests ho) (fun a' v ψ => ?_) fun _ _ _ _ _ => rfl).symm)
  rw [moveOn_other no] at hb
  clear a
  obtain ⟨o', ho', hb'⟩ := (PMF.mem_support_bind_iff _ _ _).1 hb
  obtain ⟨m, hm, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hb'
  rcases z : sends o'.2.1 x o'.1 with _ | ⟨j, l⟩ <;> rw [z] at hm
  · rw [(PMF.mem_support_pure_iff _ _).1 hm]; rfl
  · rcases post_who hm with ⟨-, y⟩ | ⟨_, -, -, y⟩ <;> simp only [comp_def, y]
    exact update_of_ne (Ne.symm (((leaves_fixed (leaves_serve (sends_step (Q := Q) no B) _ _) _ _ (mem_base ho')).1 j l z).2 a' v ψ)) ..
set_option maxRecDepth 8000 in
theorem along_finish (G : Given R C' ε) (big : 72 * Γ.T ≤ R.modulus) {s V S} {n i j ψ} (st) (sd : Sided M B W) (al : Along C' Q g key k (B, s, V) ((B, S), (B, s, V), L)) :
    Coupled (fun r r' => r.1 = r'.1 ∧ AlongAll C' Q g key k r.2 r'.2) 1 0
      ((base Q g key (.act n (.finish i j ψ)) (B, s, V)).map fun o => (complete B W (.act n (.finish i j ψ)) o.1, (M, o.2.1, W), o.2.2))
      (under (under (wire C' Q g key k) (outer' e Q)) passesAll (.inr (.old (.act n (.finish i j ψ)) st)) ((plain B, S + owed W B L), (M, B, W), (B, s, V), L)) := by
  have f := al.fine
  have one := along G (by have := G.ok.size.1; omega) (.inr (.act n (.finish i j ψ))) (B, s, V) _ al
  have refused (one : Coupled (fun r r' => r.1 = r'.1 ∧ Along C' Q g key k r.2 r'.2) 1 0 (base Q g key (.act n (.finish i j ψ)) (B, s, V))
      (.pure (none, (B, S), (B, s, V), L))) : Coupled (fun r r' => r.1 = r'.1 ∧ AlongAll C' Q g key k r.2 r'.2) 1 0
      ((base Q g key (.act n (.finish i j ψ)) (B, s, V)).map fun o => (complete B W _ o.1, (M, o.2.1, W), o.2.2))
      (.pure (none, (plain B, S + owed W B L), (M, B, W), (B, s, V), L)) := by
    rw [← PMF.pure_map (fun _ : Unit => _) ()] at one ⊢
    refine via_map one fun o _ _ _ ⟨e₁, a⟩ => ?_
    obtain ⟨o, o'⟩ := o
    obtain rfl : (B, s, V) = o' := a.same
    obtain rfl : o = none := e₁
    exact ⟨rfl, rfl, rfl, sd, S, rfl, al⟩
  simp only [plainly, under, passes, pass] at one
  simp only [under, passesAll, passAll, show waits (plain B) (n, i) j = waits B (n, i) j from rfl, show (plain B).requests = B.requests from rfl,
    show (plain B).opens = B.opens from rfl, show (plain B).truth = B.truth from rfl]
  split
  swap
  next no =>
    split at one
    next w hr => exact (no _ _ w hr).elim
    next => simpa only [lawWith_pure, PMF.pure_map] using refused (by simpa only [lawWith_pure, PMF.pure_map] using one)
  next v r w hr =>
    simp only [w, hr] at one
    split_ifs at one ⊢ with c
    swap; · simpa only [lawWith_pure, PMF.pure_map] using refused (by simpa only [lawWith_pure, PMF.pure_map] using one)
    let d : Vec 5 (ZMod R.modulus) := if j = Γ.hidden r.crew then 0 else fun l => (mine W.masks W.bits r (n, i) j l : ZMod R.modulus)
    have wr (ρ) : finishOn Links.send Links.kept C' key k n i j ψ { reply := ρ, rest := rest B W (.act n (.finish i j ψ)) } (B, s, V) L =
        (finishOn Links.send Links.kept C' key k n i j ψ { reply := ρ } (B, s, V) L).map fun o => ((o.1.1, bump d o.1.2), o.2) := by
      simp only [finishOn, w]
      split_ifs
      · rw [post_rest (s := (ended B (n, i) j, s, V)) (r := r) (n, i) _ _ hr]; simp only [PMF.map_comp, comp_def, rest, hr, Option.elim, d]
      all_goals rw [PMF.pure_map]; rfl
    simp only [lawWith_map, ask, lawWith_call, wire, shown, moveOn, PMF.map_comp] at one
    simp only [under, tell, outer', All.outer, All.relay, ask, lawWith_map, lawWith_call, wire, shown, moveOn, wr, PMF.map_comp,
      show ((S + owed W B L) (.nonce (n, i) v)).2 j = (S (.nonce (n, i) v)).2 j from add_zero _]
    refine via_map one fun o ho b hb ⟨e₁, a⟩ => ?_
    obtain e₂ : b.2.1 = o.2 := a.same
    have sums : added (S + owed W B L) (bump d b.1.2) = added S b.1.2 + owed W b.2.1.1 b.2.2 := by
      have still {B' : Book p Γ} {L' : Links p R} (z : B'.requests = B.requests) (y : L'.who = L.who) : owed W B' L' = owed W B L :=
        owed_congr (s := (B, s, V)) f al.adds.noted (fun n r x => (congrArg (·[n]?) z).trans x) (fun _ _ _ => by rw [y]) fun _ _ _ _ _ => rfl
      simp only [finishOn, w] at hb
      split_ifs at hb
      rotate_left
      · rw [(PMF.mem_support_pure_iff _ _).1 hb]; exact congrArg (S + ·) (still (B' := B.close j (n, i)) (L' := L) rfl rfl).symm
      · rw [(PMF.mem_support_pure_iff _ _).1 hb]; rfl
      obtain ⟨m, hm, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hb
      rcases post_who hm with ⟨y, z⟩ | ⟨y, x₁, x₂, x₃⟩
      · simp only [y]; exact congrArg (S + ·) (still (B' := ended B (n, i) j) rfl z).symm
      simp only [x₁, bump, added_add]
      funext l
      by_cases z : l = .release (n, i) v ψ
      · subst z
        simp only [added, update_self, Pi.add_apply, owed, x₃, show (ended B (n, i) j).requests = B.requests from rfl, hr, Option.elim, d]
        split_ifs with y
        · rw [y, erase_insert_eq_erase, add_zero]
        · rw [erase_insert_of_ne y, sum_insert fun z => x₂ (mem_of_mem_erase z)]; abel
      · simp only [added, update_of_ne z, Pi.add_apply]
        cases l <;> first | rfl | simp only [owed, x₃, update_of_ne z, show (ended B (n, i) j).requests = B.requests from rfl]
    refine ⟨?_, by simp only [comp_def, e₂], by simp only [comp_def, All.up, e₂], old_sided f sd st ho, added S b.1.2, by simp only [comp_def, All.up, sums, e₂],
      by simpa only [comp_def, e₂] using a⟩
    simp only [comp_def] at e₁
    simp only [comp_def, All.up, sums, complete, e₁, hr, Option.elim, Option.map_map, show (plain b.2.1.1).sent = b.2.1.1.sent from rfl]
    rcases z : b.1.1 with _ | y
    · rfl
    refine congrArg some ?_
    by_cases all : Passes p ψ ∧ ∀ l ∈ Γ.honest r.crew, l ∈ b.2.1.1.sent (n, i)
    swap; · simp only [if_neg all]; rfl
    simp only [if_pos all] at e₁ ⊢
    refine congrArg some ?_
    have hp := waits_some w
    have hj : j ∈ Γ.honest r.crew := f.inv.sound.honest hr (by rw [(f.inv.sound.phase _ _ _ _ hp).1]; nofun)
    obtain ⟨z₀, hz, -, fin⟩ := base_finish f ψ hp hr c.1 (al.back _ _ _ (c.1 j hj)).2
    rw [fin, if_pos c.2, if_pos all.1] at ho
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho
    rw [e₂] at all
    rw [z, hz all.2] at e₁
    replace e₁ := Option.some.inj (Option.some.inj e₁)
    have tr : told B (n, i) _ _ _ = truths key (B, s, V) (n, i) v.chal := f.all_true (a := (n, i)) hr G.ok c.1
    rw [← c.2] at tr
    have who : b.2.2.who (.release (n, i) v ψ) = Γ.honest r.crew := Subset.antisymm (fun l hl => by
      obtain ⟨r', x, y⟩ := (a.adds.noted _ l hl).crew a.fine; cases hr.symm.trans x; exact y) fun l hl => by
      obtain ⟨w, x, y⟩ := a.sent _ l (all.2 l hl)
      cases x.symm.trans (c.1 l hl); exact (show (truths key (B, s, V) (n, i) v.chal).2.2 = ψ from (congrArg (·.2.2) tr).symm) ▸ y
    have cast : added S b.1.2 (.release (n, i) v ψ) = fun l => ((V.draw s (n, i)).release l : ZMod R.modulus) := by
      funext l; rw [e₁]; simp [read]
    rw [← e₁]
    refine (readAll_cast (R := R) big fun l => ?_).symm.trans ?_
    swap
    · congr 1; funext l
      simp [cast, owed, e₂, show (ended B (n, i) j).requests = B.requests from rfl, hr, who, Entries.released, mine, Finset.sum_apply]
    · have card : #((Γ.honest r.crew).erase (Γ.hidden r.crew)) + 1 ≤ Γ.T := by
        rw [card_erase_add_one (G.ok.hidden _), ← G.ok.size.2 r.crew]; exact card_le_card sdiff_subset
      have each (m : Pair) (hm : Short m) (u : ZMod 8) : -32 ≤ 8 * m.1 l + u.val ∧ 8 * m.1 l + u.val ≤ 39 := by
        have := abs_le.1 ((size_le_iff_abs.1 hm.1) l); have := ZMod.val_lt u; omega
      have lo := card_nsmul_le_sum ((Γ.honest r.crew).erase (Γ.hidden r.crew)) _ _ fun j _ => (each _ (sd.short (n, i) j) (W.bits (r.plan n i).nonce j l)).1
      have hi := sum_le_card_nsmul ((Γ.honest r.crew).erase (Γ.hidden r.crew)) _ _ fun j _ => (each _ (sd.short (n, i) j) (W.bits (r.plan n i).nonce j l)).2
      have own := each _ (al.short (n, i)) ((V.draw s (n, i)).items.1.u l)
      simp only [Pi.add_apply, Entries.released, Draw.release, nsmul_eq_mul, show (V.draw s (n, i)).masks = V.masks (n, i) from rfl] at lo hi own ⊢
      constructor <;> omega
set_option maxRecDepth 8000 in
theorem alongAll (G : Given R C' ε) (big : 72 * Γ.T ≤ R.modulus) (x) (t u) (h : AlongAll (p := p) C' Q g key k t u) :
    Coupled (fun r r' => r.1 = r'.1 ∧ AlongAll C' Q g key k r.2 r'.2) 1 0
      ((run Q g key (Entries.outer Q e x t.1) t.2.1 t.2.2).map fun r => (r.1.1, r.1.2, r.2)) (under (under (wire C' Q g key k) (outer' e Q)) passesAll x u) := by
  obtain ⟨⟨M, B, W⟩, s, V⟩ := t
  obtain ⟨⟨B₀, S₀⟩, t₀, s', L⟩ := u
  obtain ⟨rfl, rfl, sd, S, rfl, al⟩ : t₀ = (M, B, W) ∧ B₀ = plain B ∧ Sided M B W ∧ ∃ S, S₀ = S + owed W B L ∧
    Along C' Q g key k (B, s, V) ((B, S), s', L) := h
  obtain rfl : s' = (B, s, V) := al.same
  have big' : 72 ≤ R.modulus := by have := G.ok.size.1; omega
  have f := al.fine
  rcases x with x | ⟨x, st⟩ | ⟨n, x⟩
  · simp only [under, passesAll, outer', All.outer, lawWith_map, lawWith_call, PMF.map_comp, comp_def]
    rw [show wire C' Q g key k (.inl x) ((B, s, V), L) = .pure (g x, (B, s, V), L) from rfl, PMF.pure_map,
      show run Q g key (Entries.outer Q e (.inl x) (M, B, W)) s V = .pure ((g x, M, B, W), s, V) from rfl, PMF.pure_map]
    exact .pure ⟨rfl, rfl, rfl, sd, S, rfl, al⟩
  swap
  · have rs := relay_step (e := e) (C' := C') (k := k) (L := L) (n := n) G.ok f.inv x {} M W
    simp only [under, passesAll, passAll, tell, outer', All.outer, Entries.outer, lawWith_map, lawWith_call, rs, PMF.map_comp, comp_def]
    intro F F' _ le
    rw [one_mul, add_zero, mean_map, mean_map]
    refine mean_mono _ fun o ho => le _ _ ⟨rfl, rfl, rfl, (step_sided f.inv sd ho).1, S, ?_, ?_⟩
    · exact congrArg (S + ·) (owed_congr (s := (B, s, V)) (L' := L) f al.adds.noted (fun n r z => (congrArg (·[n]?) (step_sided f.inv sd ho).2.1).trans z) (fun _ _ _ => rfl) (step_sided f.inv sd ho).2.2).symm
    · exact quiet_run G big' (relay_costs e Q (fun _ => (if_pos (.inl ⟨_, rfl⟩)).le) n (fun _ a b => (if_pos (.inr ⟨_, rfl, a, b⟩)).le) x {} _) al _
        (rs ▸ (PMF.mem_support_map_iff _ _ _).2 ⟨o, ho, rfl⟩)
  have lhs : (run Q g key (Entries.outer Q e (.inr (.old x st)) (M, B, W)) s V).map (fun r => (r.1.1, r.1.2, r.2)) =
      (base Q g key x (B, s, V)).map fun o => (complete B W x o.1, (M, o.2.1, W), o.2.2) := by
    simp only [Entries.outer, Entries.relay, run_map, base_run G.ok f.inv, PMF.map_comp, comp_def]
  rw [lhs]
  rcases call_cases x with ⟨n, i, j, ψ, rfl⟩ | no
  exacts [along_finish G big st sd al, along_other G big st no sd al]
theorem followAll_run (ok : e.Ok) (G : Given R C' ε) (big : 72 * Γ.T ≤ R.modulus) (A : Entries.Network p Γ α) (φ : α → List Bytes → ℝ≥0∞) (one : ∀ a l, φ a l ≤ 1) :
    mean (fixed (V := fun _ => Out) g (A.serve (Entries.front Q key e) ({}, {}, {}, 0))) (fun r => φ r.1 r.2.2.1.signed) ≤
      mean (fixed (V := fun _ => Out) g ((followAll R A).serve (held e C' Q key k) start)) fun r => φ r.1 r.2.1.1.2.1.signed := by
  let b₀ := ({} : Named R).bad
  have e1 := congrArg (mean · fun r => φ r.1 r.2.1.2.1.signed) (lawWith_abs (h := fun x s => fixed (V := fun _ => Out) g (Entries.front Q key e x s))
    (fun t => ((t.1, t.2.1, t.2.2.1), t.2.2.2)) Entries.front_early A ({}, {}, {}, 0))
  have e2 := early_lazily (unif High) 0 (Entries.kind Q) (Entries.core Q g key e) A (fun r => φ r.1 r.2.2.1.signed) ({}, {}, {}) 0
  have e3 := mean_le_until (Doom := fun _ => False) (F := fun r => φ r.1 r.2.1.2.1.signed) (F' := fun r => φ r.1 r.2.1.2.1.signed)
    (fun _ _ d => d.elim) (fun x t u h _ => (Entries.couple (g := g) (key := key) (Q := Q) ok x t u h).mono (fun _ _ => .inr) le_rfl le_rfl)
    (fun _ => one ..) (fun _ _ d => d.elim) (fun a t u h => by rw [h.2.1]; exact le_rfl) A
    (s := (({}, {}, {}), fun _ => .pure 0)) (t := (({}, {}, {}), {}, {})) ⟨rfl, rfl, Rel.begin⟩
  have e4 := mean_le_until (Doom := fun _ => False) (F := fun r => φ r.1 r.2.1.2.1.signed) (F' := fun r => φ r.1 r.2.2.2.1.1.signed)
    (fun _ _ d => d.elim) (fun x t u h _ => (alongAll (e := e) (Q := Q) (g := g) (key := key) (k := keys b₀ k) G big x t u h).mono (fun _ _ => .inr) le_rfl le_rfl)
    (fun _ => one ..) (fun _ _ d => d.elim) (fun a t u h => by obtain ⟨S, -, h⟩ := h.2.2.2; rw [show u.2.2.1 = _ from h.same]) A
    (s := (({}, {}, {}), {}, {})) (t := (({}, 0), ({}, {}, {}), ({}, {}, {}), {})) ⟨rfl, rfl, ⟨fun _ _ h => absurd rfl h, fun _ _ => ⟨by simp [size], by simp [size]⟩⟩, 0,
      funext fun l => by cases l <;> simp [owed], rfl, rfl, .start, ⟨⟨rfl, rfl, fun l => ⟨empty_subset _, by cases l <;> simp [lift]⟩⟩, fun _ _ _ _ => rfl, nofun⟩, nofun,
      fun _ => ⟨by simp [size], by simp [size]⟩, nofun⟩
  have keeps : MoulinCores.Costs (changes b₀) (hide e Q (followAll R A)) 0 := by
    let c (y : Bytes ⊕ All.Move p R) : ℕ := y.elim (fun _ => 0) fun y => if y.2.bad = b₀ then 0 else 1
    have : MoulinCores.Costs c (followAll R A) 0 := by
      refine (MoulinCores.Costs.serve (c := fun _ => 0) ?_ (.zero _ _) _).map
      rintro (x | ⟨x, st⟩ | x) ⟨B, S⟩
      · exact .map (.call le_rfl)
      · rcases call_cases x with ⟨n, i, j, ψ, rfl⟩ | h
        · simp only [passesAll, passAll]; split
          exacts [.ite (.map (.call (if_pos rfl).le)) trivial, trivial]
        · cases x with
          | act n y => cases y <;> first | exact (h trivial).elim | exact .map (.call (if_pos rfl).le)
          | _ => exact .map (.call (if_pos rfl).le)
      · exact .map (.call (if_pos rfl).le)
    rw [hide_eq]
    refine (MoulinCores.Costs.serve ?_ this _).map
    rintro (x | ⟨⟨x, st⟩ | ⟨n, x⟩, N⟩) ⟨M, B, W⟩
    · exact .map (.map (.call (if_pos fun _ => rfl).le))
    · refine .map (.map (.call ?_))
      simp only [c, Sum.elim_inr]; split_ifs with z
      · exact (if_pos fun _ => by cases x <;> simp [named, z]).le
      · unfold changes; split_ifs <;> simp
    · exact .map ((relay_costs e Q (c := changes b₀) (fun _ => (if_pos fun _ => rfl).le) n (fun _ _ _ => (if_pos fun _ => rfl).le) x N (M, B, W)).le (Nat.zero_le _))
  have e5 := congrArg (mean · fun r => φ r.1 r.2.1.1.1.signed) (wired_keeps (C' := C') (Q := Q) (g := g) (key := key) (k := k) keeps (({}, {}, {}), {}))
  simp only [mean_map] at e1 e5
  rw [fixed_serve, fixed_serve, run_eq e C' Q ok _ g key k φ one, e5, hide_eq, lawWith_map, mean_map, mean_lawWith_serve, followAll, lawWith_map, mean_map,
    mean_lawWith_serve]
  exact e1.trans_le (e2.trans_le (e3.trans e4))

/-- **The game on messages with all entries gives the adversary all that the ideal steps give.** -/
theorem followsAll (ok : e.Ok) (G : Given R C' ε) (big : 72 * Γ.T ≤ R.modulus) (A : Entries.Network p Γ (Bytes × Sig)) :
    Pr (Entries.signing e Q A) ≤ Pr (All.game e C' Q (followAll R A)) := pr_le _ _ fun g => by
  simp only [Entries.signing, All.game, dealt, fixed_seq, fixed_draw, ← mean_ind_true, mean_bind, mean_bind', mean_pure', fixed_ret, mean_pure]
  exact mean_mono _ fun key _ => le_mean _ fun k _ => followAll_run ok G big A
    (fun a l => mean (fixed (V := fun _ => Out) g (accepts call 55 key.pub.pk a.1 a.2)) fun b => ind (b ∧ a.1 ∉ l)) fun _ _ => mean_ind_le_one _ _
open NunatakCores.Witness Entries.Witness in
/-- **A run on messages with all entries reaches a signature.** -/
theorem playsAll {R : Rings five} {C' : Finset five.Party} (G : Given R C' ε) (big : 72 * 3 ≤ R.modulus) (hQ : 1 ≤ Q) (hs : Short key.2) (k : five.Party → R.Keys)
    (msg : Bytes) : ∃ r ∈ (fixed (V := fun _ => Out) g ((followAll R (do
      let e ← entries nil 1 0; pure (e.1, ← Entries.Witness.rest nil (e.2.2.getD 0) (e.2.1.getD 0) msg))).serve (held extra C' Q key k) start)).support,
    r.2.1.1.2.1.signed = [msg] ∧ ∃ sum, r.1.2.2.2 = some sum ∧ accepted g key.pub.pk (msg, formed key.pub.pk
      (take 48 (g (muOf g key.pub.pk msg ++ w1Encode r.1.2.1))) (chalOf g key.pub.pk msg r.1.2.1) r.1.2.1 r.1.2.2.1 r.1.1 sum) = 1 := by
  obtain ⟨r, hr, h⟩ := plays_all (Q := Q) (g := g) hQ hs msg
  by_contra no
  push Not at no
  have := followAll_run (Q := Q) (g := g) (key := key) (k := k) extra_ok G big (do
    let e ← entries nil 1 0; pure (e.1, ← Entries.Witness.rest nil (e.2.2.getD 0) (e.2.1.getD 0) msg)) (fun a l => ind (a = r.1 ∧ l = [msg])) fun _ _ => ind_le_one _
  replace this := this.trans_eq ((mean_congr _ (g' := fun _ => 0) fun y hy => ind_neg fun e => by
    obtain ⟨s, a, b⟩ := h.2; exact no y hy e.2 s (e.1 ▸ a) (e.1 ▸ b)).trans (mean_const ..))
  refine hr (le_antisymm (((mean_ind_eq _ r).symm.trans_le (mean_mono _ fun y _ => ind_mono ?_)).trans this) zero_le)
  rintro rfl; exact ⟨rfl, h.1⟩
end NunatakCores.Wire.Witness
