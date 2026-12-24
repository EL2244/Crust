import Nunatak.Engine.Keygen.Proof.Wire.Accept
import Common.Tools.Coupled
/-! # The receiver's own verdict against the ideal link's

The two games in the middle that unwrap the bytes between the honest parties differ only if a receiver meets a guessed tag. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Wire
open Classical Function Common Common.Channels Nunatak.Protocol Hybrids Honest
open scoped ENNReal
variable {G : FieldQ} {κ : Kem} {Yb α β : Type} {L : ℕ}

/-- Both laws are coupled along equal values that meet `P`, up to `ε`, each way. -/
def Near (P : α → Prop) (ε : ℝ≥0∞) (p p' : PMF α) : Prop :=
  Coupled (fun a b => a = b ∧ P a) 1 ε p p' ∧ Coupled (fun a b => a = b ∧ P a) 1 ε p' p
theorem Near.same {P : α → Prop} {ε : ℝ≥0∞} {p : PMF α} (h : ∀ a ∈ p.support, P a) : Near P ε p p := by
  have : Coupled (fun a b => a = b ∧ P a) 1 ε p p := fun F F' _ e => by
    rw [one_mul]; exact (mean_mono p fun a ha => e a a ⟨rfl, h a ha⟩).trans le_self_add
  exact ⟨this, this⟩
theorem Near.bind {P : α → Prop} {ε : ℝ≥0∞} (μ : PMF β) {f g : β → PMF α} (h : ∀ b, Near P ε (f b) (g b)) :
    Near P ε (μ.bind f) (μ.bind g) := by
  constructor <;> refine ((Coupled.refl μ).bind (k₂ := 1) (ε₂ := ε) ?_).mono (fun _ _ h => h) (by simp) (by simp) <;>
    rintro b _ rfl
  exacts [(h b).1, (h b).2]
theorem Near.bad {P : α → Prop} {ε : ℝ≥0∞} {μ : PMF β} {f g : β → PMF α} (Bad : β → Prop) (hb : mean μ (fun b => ind (Bad b)) ≤ ε)
    (h : ∀ b ∈ μ.support, ¬ Bad b → f b = g b ∧ ∀ a ∈ (g b).support, P a) : Near P ε (μ.bind f) (μ.bind g) := by
  constructor <;> intro F F' h1 e <;> rw [one_mul, mean_bind, mean_bind] <;>
    refine (mean_le_add_bad μ (B := Bad) (fun b => mean_le_one _ h1) fun b hb nb => ?_).trans (add_le_add le_rfl hb) <;>
    rw [(h b hb nb).1] <;> exact mean_mono _ fun a ha => e a a ⟨rfl, (h b hb nb).2 a ha⟩
theorem Near.map {P : α → Prop} {P' : β → Prop} {ε : ℝ≥0∞} {p p' : PMF α} (h : Near P ε p p') (f : α → β)
    (i : ∀ a, P a → P' (f a)) : Near P' ε (p.map f) (p'.map f) :=
  ⟨.map (h.1.mono (by rintro a _ ⟨rfl, x⟩; exact ⟨rfl, i a x⟩) le_rfl le_rfl),
    .map (h.2.mono (by rintro a _ ⟨rfl, x⟩; exact ⟨rfl, i a x⟩) le_rfl le_rfl)⟩

variable [Fintype Yb] [Nonempty Yb] {C : Code G L} {nm : Str64 → Bytes → Str64} {Mac : Str32 → Bytes → Tag}
  {F : Str32 → Name → (Yb × Link L) × KRec G} {c : Party} {expandA : Rho → Mat} {T : (x : Call G κ) → x.Reply}
  {U : PrfCall (ℕ × Str64) → Rec G Yb L} {k : ℕ} {r : Run G κ (Yb × Link L)} {S : Wires} {W W' : Tabs₂ L} {i : Party}
omit [Fintype Yb] [Nonempty Yb] in
theorem Sent.grow {hd : Handle} (h : Sent C nm c k r S W) (a : At hd W W') : Sent C nm c k r S W' := fun ρ w x hw e =>
  let ⟨l, hd, b, t, P, s, d, tg, pd, y⟩ := h ρ w x hw e
  ⟨l, hd, b, t, P, s, d, a.2.1 _ _ tg, a.1 _ _ pd, y⟩
variable (C nm c k) in
/-- What holds of a run after a delivery, and the tables changed at handles of that run alone. -/
def After (W : Tabs₂ L) (r : Run G κ (Yb × Link L)) (S : Wires) (W' : Tabs₂ L) : Prop :=
  (Placed r ∧ Sent C nm c k r S W' ∧ Fresh C c k (fun _ _ => False) r S W') ∧
    (∀ z, z.1.1 ≠ k → W'.1 z = W.1 z) ∧ ∀ z, z.1.1 ≠ k → W'.2 z = W.2 z
theorem after_rest {W₀ : Tabs₂ L} {hd : Handle} (e : hd.1 = k) (a₀ : At hd W₀ W) (hn : Placed r) (hS : Sent C nm c k r S W)
    (hF : Fresh C c k (fun ρ w => ρ + 1 = (r.party i).stage ∧ w = third i c) r S W) (hi : i ≠ c) {ib : Option (Outbox G κ)} :
    ∀ y ∈ (lawWith (zHost L) (rest C nm Mac F c expandA T U k r S i ib) W).support, After C nm c k W₀ y.1.2.1 y.1.2.2 y.2 := by
  obtain ⟨n₁, n₂, n₃⟩ := third_facts i c hi
  have far {W' : Tabs₂ L} {hd' : Handle} (e' : hd'.1 = k) (a : At hd' W W') :
      (∀ z, z.1.1 ≠ k → W'.1 z = W₀.1 z) ∧ ∀ z, z.1.1 ≠ k → W'.2 z = W₀.2 z :=
    ⟨fun z h => (a.2.2.1 z fun x => h (x ▸ e')).trans (a₀.2.2.1 z fun x => h (x ▸ e)),
      fun z h => (a.2.2.2 z fun x => h (x ▸ e')).trans (a₀.2.2.2 z fun x => h (x ▸ e))⟩
  intro y hy
  obtain ⟨Tb, rfl | ⟨ib', x, o, -, ok, e₁, wr⟩⟩ := mem_rest hn hi hy
  · have st (j : Party) : ((Run.after { r with tables := Tb } i (r.party i).stage none).party j).stage = (r.party j).stage ∧
        ((Run.after { r with tables := Tb } i (r.party i).stage none).party j).sid = (r.party j).sid ∧
        ((r.party j).stopped ∨ j = i → ((Run.after { r with tables := Tb } i (r.party i).stage none).party j).stopped) := by
      simp only [Run.after]
      by_cases a : j = i
      · rw [a, update_self]; exact ⟨rfl, rfl, fun _ => rfl⟩
      · rw [update_of_ne a]; exact ⟨rfl, rfl, fun h => h.resolve_right a⟩
    refine ⟨⟨hn.stop i (r.party i).stage Tb, fun ρ w x hw h => ?_, fun s ρ w y l hw h => .inr ?_⟩, far e (.refl hd W)⟩
    · rw [(st w).1, (st w).2.1]; exact hS ρ w x hw h
    · rcases hF s ρ w y l hw h with ⟨-, rfl⟩ | h | h
      · exact .inl (.inr ((st _).2.2 (.inr n₃)))
      · exact .inl (h.imp (by rw [(st _).1]; exact id) fun h => (st _).2.2 (.inl h))
      · exact .inr (by rw [(st w).2.1]; exact h)
  obtain ⟨⟨o', r', S'⟩, W'⟩ := y
  cases e₁
  dsimp only at wr ⊢
  generalize hs : (r.party i).stage = s at *
  have mine : (Run.after { r with tables := Tb } i s (some x)).party i = x.2 := update_self ..
  have theirs {j : Party} (a : j ≠ i) : (Run.after { r with tables := Tb } i s (some x)).party j = r.party j := update_of_ne a ..
  have old {ρ : ℕ} {w : Party} (hw : w ≠ c) (h : S ρ w ≠ none) : (r.party w).stage ≤
      ((Run.after { r with tables := Tb } i s (some x)).party w).stage ∧
      ((Run.after { r with tables := Tb } i s (some x)).party w).sid = (r.party w).sid ∧
      (Run.after { r with tables := Tb } i s (some x)).sent ρ w = r.sent ρ w ∧ update S s (update (S s) i o) ρ w = S ρ w := by
    obtain ⟨x', h⟩ := Option.ne_none_iff_exists'.1 h
    obtain ⟨l, _, _, _, _, -, d, -⟩ := hS ρ w x' hw h
    by_cases a : w = i
    · subst a
      have ne : ρ ≠ s := by omega
      rw [mine, ok.stage, (ok.late (by have := d.round.1; omega)).1]
      exact ⟨by omega, rfl, by simp only [Run.after, update_of_ne ne], by rw [update_of_ne ne]⟩
    · rw [theirs a]
      refine ⟨le_rfl, rfl, ?_, ?_⟩ <;> by_cases b : ρ = s <;> simp [Run.after, b, update_of_ne, a]
  have out : (Run.after { r with tables := Tb } i s (some x)).sent s i = x.1 := by simp only [Run.after, update_self]
  have due {h b} (e : x.1 (third i c) = some (.body h b)) : Due r.roles s i (third i c) b := by
    have s₂ : 2 ≤ (r.party i).stage := by
      by_contra n
      have := ok.cast (by omega) (third i c)
      rw [e] at this; cases this
    have me : x.2.me = i := ok.base.1.trans (hn i).1
    obtain ⟨_, _, e', d, -⟩ := ((ok.gave s₂) (third i c) (by rwa [me])).2 _ e
    cases e'
    rwa [me, ok.base.2.1, (hn i).2, hs] at d
  refine ⟨⟨hn.step s Tb ok, fun ρ w x' hw h => ?_, fun s' ρ w y l hw h => .inr ?_⟩, far rfl wr.at⟩
  · by_cases a : ρ = s ∧ w = i
    · obtain ⟨rfl, rfl⟩ := a
      rw [update_self, update_self] at h
      rcases wr with ⟨-, rfl, -⟩ | ⟨hd', b, t, P, e₁, rfl, p₁, p₂⟩ <;> cases h
      rw [mine, out]
      exact ⟨by rw [ok.stage]; omega, hd', b, t, P, e₁, due e₁, p₁.1, p₂.1, rfl⟩
    · have h' : S ρ w = some x' := by
        by_cases b : ρ = s
        · rwa [b, update_self, update_of_ne fun z => a ⟨b, z⟩, ← b] at h
        · rwa [update_of_ne b] at h
      obtain ⟨o₁, o₂, o₃, -⟩ := old hw (by rw [h']; nofun)
      obtain ⟨l, z⟩ := hS.grow wr.at ρ w x' hw h'
      rw [o₂, o₃]
      exact ⟨by omega, z⟩
  · by_cases a : W.2 ((k, s', place ρ w), y) = none
    · rcases wr with ⟨-, -, rfl⟩ | ⟨hd', b, t, P, e₁, rfl, p₁, p₂⟩
      · exact absurd a h
      have z : ((k, s', place ρ w), y) = _ := by_contra fun n => h ((p₁.2.1 _ n).trans a)
      cases congrArg (·.2) z
      cases congrArg (·.1.2.1) z
      obtain ⟨rfl, rfl⟩ := place_inj l (due e₁).round.2 (congrArg (·.1.2.2) z)
      rw [mine, out, update_self, update_self]
      exact .inr ⟨rfl, nofun, hd', b, e₁, rfl⟩
    rcases hF s' ρ w y l hw a with ⟨e₁, rfl⟩ | h | ⟨e₁, h, z⟩
    · exact .inl (.inl (by rw [n₃, mine, ok.stage]; omega))
    · refine .inl ?_
      unfold Done at h ⊢
      by_cases b : third w c = i
      · rw [b] at h ⊢
        rw [mine, ok.stage, ok.base.2.2.2]
        exact h.imp (fun h => by omega) id
      · rwa [theirs b]
    · obtain ⟨-, o₂, o₃, o₄⟩ := old hw h
      rw [o₂, o₃, o₄]
      exact .inr ⟨e₁, h, z⟩
omit [Fintype Yb] [Nonempty Yb] in
theorem took_peer {τ} {st st' : PState G κ} {ρ : ℕ} {a b : Option (Msg G κ)} (hme : st.me = i) (hi : i ≠ c)
    (h : Took τ st ρ (pairUp c i a b) st') : (b.isSome ↔ (due st.roles ρ (third i c) i).isSome) ∧
      ∀ m, b = some m → ∃ hd x, m = .body hd x ∧ Sound.Ok τ (headsFrom (st.keep ρ (third i c) x) ρ (third i c)) hd := by
  obtain ⟨n₁, n₂, -⟩ := third_facts i c hi
  have := h (third i c) (by rwa [hme])
  simp only [pairUp, if_neg n₁, if_true, hme] at this
  exact ⟨this.1, fun m hm => let ⟨hd, x, e, o, _⟩ := this.2.2 m hm; ⟨hd, x, e, o⟩⟩
theorem near_deliver (hn : Placed r) (hS : Sent C nm c k r S W) (hF : Fresh C c k (fun _ _ => False) r S W) (hi : i ≠ c)
    (live : ¬ (r.party i).done) (bad : Option (Msg G κ)) (honest : Bool) (xs : Party → Option Bytes) :
    Near (fun y => After C nm c k W y.1.2.1 y.1.2.2 y.2) (2 ^ 256)⁻¹
      (lawWith (zHost L) (midDeliver C nm Mac F c expandA T U .real k r S i bad honest xs) W)
      (lawWith (zHost L) (midDeliver C nm Mac F c expandA T U .ghost k r S i bad honest xs) W) := by
  obtain ⟨n₁, n₂, n₃⟩ := third_facts i c hi
  have still {ib : Option (Outbox G κ)} := after_rest (Mac := Mac) (F := F) (expandA := expandA) (T := T) (U := U) (ib := ib)
    (hd := (k, 0, place 0 0)) rfl (.refl _ W) hn hS (fun s ρ w y l hw h => (hF s ρ w y l hw h).imp_left False.elim) hi
  unfold midDeliver
  dsimp only
  split
  · exact .same still
  rename_i h3
  replace h3 : 3 ≤ (r.party i).stage := by omega
  simp only [lawWith_sample_seq]
  refine .bind _ fun a => ?_
  rcases e : xs (third i c) with _ | x
  · simp only [recv, arrive, via_pure, pure_bind, verdict, true_or, if_true, inboxOf, if_neg n₁, Option.isSome_none,
      Bool.false_eq_true, false_and, if_false]
    exact .same still
  simp only [recv, arrive, via_map, bind_assoc, bind_map_left, pure_bind, lawWith_seq]
  refine .bad _ (accept_le hn hS hF hi live h3 x) fun y hy good => ⟨?_, ?_⟩
  swap
  · have a₁ := at_pair F c T U k _ _ _ _ _ W y hy
    refine after_rest rfl a₁ hn (hS.grow a₁) (fun s ρ w z l hw h => ?_) hi
    by_cases b : W.2 ((k, s, place ρ w), z) = none
    · have : (k, s, place ρ w) = _ := by_contra fun n => h ((a₁.2.2.2 _ n).trans b)
      have l' : (r.party i).stage - 1 ≤ 8 := by unfold PState.done at live; omega
      obtain ⟨rfl, rfl⟩ := place_inj l l' (congrArg (·.2.2) this)
      exact .inl ⟨by omega, rfl⟩
    · exact .inr ((hF s ρ w z l hw b).resolve_left id)
  obtain ⟨o, W₁⟩ := y
  have peer : inboxOf c r i none true (third i c) = if (r.party i).sid = (r.party (third i c)).sid then
      r.sent ((r.party i).stage - 1) (third i c) i else none := by
    simp only [inboxOf, if_neg n₁, if_true, true_and, show 1 ≤ (r.party i).stage by omega,
      show ¬ (r.party i).stage ≤ 2 by omega, false_or]
  rcases o with _ | m
  swap
  · obtain ⟨g₁, g₂, g₃⟩ := not_not.1 fun n => good ⟨m, rfl, n⟩
    simp only [verdict, g₂, or_true, if_true, Option.isSome_some, peer, if_pos g₁, g₃, Option.map_some]
  unfold verdict
  split
  swap
  · rfl
  rename_i v
  replace v : S ((r.party i).stage - 1) (third i c) = some x := (v.resolve_left nofun).symm
  rcases a with _ | a
  · rfl
  obtain ⟨-, hd, b, t, P, s₀, due, -⟩ := hS _ _ x n₁ v
  rw [n₃] at s₀ due
  have fails := rest_fails (F := F) (expandA := expandA) (T := T) (U := U) (k := k) (S := S) hn hi h3
    (ib := pairUp c i a (inboxOf c r i none true (third i c))) fun st' tk => by
      obtain ⟨t₁, t₂⟩ := took_peer (hn i).1 hi tk
      rw [peer] at t₁ t₂
      split at t₁
      · rename_i sid
        rw [if_pos sid] at t₂
        obtain ⟨_, _, e', ok⟩ := t₂ _ s₀
        cases e'
        rw [accept_sent hn hS hi sid v s₀ ((Calm.headsFrom ..).ok.1 ok)] at hy
        cases (PMF.mem_support_pure_iff _ _).1 hy
      · rw [(hn i).2, due.1] at t₁
        simp at t₁
  simp only [Option.map_none, Option.bind_some, Option.isSome_some, Option.map_some, rest, Option.elim_some, Option.elim_none,
    fails, pure_bind, lawWith_sample_seq, PMF.pure_bind]

variable (C nm c) in
/-- What holds of the runs, the bytes shown and the tables. -/
def Whole (u : (List (Run G κ (Yb × Link L)) × (ℕ → Wires)) × Tabs₂ L) : Prop :=
  (∀ k r, u.1.1[k]? = some r → Placed r ∧ Sent C nm c k r (u.1.2 k) u.2 ∧ Fresh C c k (fun _ _ => False) r (u.1.2 k) u.2) ∧
    ∀ k, u.1.1.length ≤ k → (∀ ρ w, u.1.2 k ρ w = none) ∧ ∀ s pl y, u.2.2 ((k, s, pl), y) = none
omit [Fintype Yb] [Nonempty Yb] in
/-- The call is a delivery. -/
def isDeliver (x : Call G κ ⊕ Ask G κ Yb) : Bool := x matches .inr (.deliver ..)
theorem near_host (x : Call G κ ⊕ Ask G κ Yb) {u : (List (Run G κ (Yb × Link L)) × (ℕ → Wires)) × Tabs₂ L} (h : Whole C nm c u) :
    Near (fun y => Whole C nm c y.2) ((isDeliver x).toNat * (2 ^ 256)⁻¹)
      (under (zHost L) (midHost C nm Mac F c expandA T U .real) x u)
      (under (zHost L) (midHost C nm Mac F c expandA T U .ghost) x u) := by
  obtain ⟨⟨s, S⟩, W⟩ := u
  have quiet {α : Type} (a : α) (ε : ℝ≥0∞) : Near (fun y => Whole C nm c y.2) ε
      ((lawWith (zHost L) (pure (a, s, S)) W).map fun r => (r.1.1, r.1.2, r.2))
      ((lawWith (zHost L) (pure (a, s, S)) W).map fun r => (r.1.1, r.1.2, r.2)) :=
    .same fun y hy => by rw [lawWith_pure, PMF.pure_map] at hy; cases (PMF.mem_support_pure_iff _ _).1 hy; exact h
  rcases x with x | ρ | ⟨k, i, bad, honest, xs⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩
  · exact quiet _ _
  rotate_left 2
  iterate 3 exact quiet _ _
  · refine .same fun y hy => ?_
    simp only [under, midHost, Run.draw, map_bind, map_pure, lawWith_sample_seq, lawWith_pure, PMF.map_bind, PMF.pure_map,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hy
    obtain ⟨_, -, _, -, _, -, rfl⟩ := hy
    refine ⟨fun k r e => ?_, fun k l => h.2 k (by simp at l; dsimp only; omega)⟩
    by_cases l : k < s.length
    · exact h.1 k r (by rwa [List.getElem?_append_left l] at e)
    have lt := (List.getElem?_eq_some_iff.1 e).1
    obtain rfl : k = s.length := by simp only [List.length_append, List.length_singleton] at lt; omega
    rw [List.getElem?_concat_length] at e
    cases e
    exact ⟨fun _ => ⟨rfl, rfl⟩, fun ρ w x _ e => absurd (((h.2 _ le_rfl).1 ρ w).symm.trans e) nofun,
      fun s' ρ w y _ _ e => absurd ((h.2 _ le_rfl).2 _ _ _) e⟩
  simp only [under, midHost]
  split
  · exact quiet _ _
  rename_i r e
  split
  · exact quiet _ _
  rename_i a
  obtain ⟨h₁, h₂, h₃⟩ := h.1 k r e
  have lt := (List.getElem?_eq_some_iff.1 e).1
  simp only [lawWith_map, PMF.map_comp, isDeliver, Bool.toNat_true, Nat.cast_one, one_mul]
  refine (near_deliver h₁ h₂ h₃ (fun x => a (.inl x)) (fun x => a (.inr x)) bad honest xs).map _ ?_
  rintro ⟨⟨o, r', S'⟩, W'⟩ ⟨g, f₁, f₂⟩
  refine ⟨fun j q e' => ?_, fun j l => ?_⟩ <;> dsimp only [comp] at *
  · by_cases b : k = j
    · subst b
      rw [List.getElem?_set_self lt] at e'
      cases e'
      rwa [update_self]
    rw [List.getElem?_set_ne b] at e'
    obtain ⟨g₁, g₂, g₃⟩ := h.1 j q e'
    rw [update_of_ne (Ne.symm b)]
    refine ⟨g₁, fun ρ w x hw y => ?_, fun s' ρ w y l hw z => g₃ s' ρ w y l hw (by rwa [f₂ _ (Ne.symm b)] at z)⟩
    obtain ⟨l, hd, b', t, P, s₁, d, tg, pd, z⟩ := g₂ ρ w x hw y
    exact ⟨l, hd, b', t, P, s₁, d, (f₂ _ (Ne.symm b)).trans tg, (f₁ _ (Ne.symm b)).trans pd, z⟩
  · rw [List.length_set] at l
    have b : j ≠ k := by omega
    rw [update_of_ne b]
    exact ⟨(h.2 j l).1, fun s' pl y => (f₂ _ b).trans ((h.2 j l).2 s' pl y)⟩
/-- **The two verdicts**: one guessed tag for each delivery. -/
theorem mid_near (B : Adversary G κ Yb) {d : ℕ} (hd : B.Calls isDeliver d) :
    midWins C nm Mac F c expandA T U .real B ≤ midWins C nm Mac F c expandA T U .ghost B + d * (2 ^ 256)⁻¹ ∧
      midWins C nm Mac F c expandA T U .ghost B ≤ midWins C nm Mac F c expandA T U .real B + d * (2 ^ 256)⁻¹ := by
  have init : Whole C nm c ((([], fun _ _ _ => none) : List (Run G κ (Yb × Link L)) × (ℕ → Wires)), fun _ => none, fun _ => none) :=
    ⟨fun _ _ e => by simp at e, fun _ _ => ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩⟩
  simp only [midWins, wins_serve]
  constructor <;> refine (Coupled.run_mean (κ := 1) (Inv := fun _ u u' => u = u' ∧ Whole C nm c u) le_rfl ?_ (.of_calls hd)
    ⟨rfl, init⟩ ind_le_one).trans_eq (by rw [one_pow, one_mul]; rfl) <;> rintro x u _ n - ⟨rfl, h⟩
  · exact (near_host x h).1.mono (by rintro a _ ⟨rfl, x⟩; exact ⟨rfl, rfl, x⟩) (by simp) le_rfl
  · exact (near_host x h).2.mono (by rintro a _ ⟨rfl, x⟩; exact ⟨rfl, rfl, x⟩) (by simp) le_rfl

end Nunatak.Engine.Keygen.Wire
