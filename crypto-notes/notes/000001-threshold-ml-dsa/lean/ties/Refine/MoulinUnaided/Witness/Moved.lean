import Refine.MoulinUnaided.Witness.Moves
/-! # Key generation and a resharing on code, for draws with short wide masks -/
noncomputable section
namespace Refine.MoulinUnaided.Forced
open Common Common.Threshold Common.Channels _root_.Moulin _root_.MoulinUnaided Finset Classical Function Middle Refine.Feed
open _root_.MoulinUnaided.Controls
open IdealSigner (Oracle)
variable {σ : Setup} {g : Table} {c : Config (Game σ)} {cmds : List (ℕ × ℕ × Command τ)} {notes : List (ℕ × ℕ × Note τ)}
  {m m₀ m' w w' : Machine} {κ : ℕ → Option Kept} {E : List (Event (Game σ))} {z z' : Prep × Pair} {B : Board rounds}
  {sid : ℕ} {t : Task} {s : Pair} {x : _root_.MoulinUnaided.Keying} {D : Auth}

theorem fits_of {f : Fetched} (h : f.keying = x.total s) (h' : f.wide = x.wide) (sh : Short x) : KeyingFits f := by
  rw [KeyingFits, h, h']
  refine ⟨size_le_iff_abs.2 fun i => ?_, fun r k => ?_, fun r k => ⟨_, rfl⟩, fun k => ?_, fun r k => ⟨_, rfl⟩⟩
  · refine Fin.addCases (m := 5 * 256) (n := 21) (fun j => ?_) (fun j => ?_) i
    · rw [wideValues, Fin.append_left]; exact (sh.1 j).le.trans (by norm_num)
    · rw [wideValues, Fin.append_right]; exact (sh.2 j).le.trans (by norm_num)
  · cases k <;> exact ⟨_, rfl⟩
  · fin_cases k <;> exact ⟨_, rfl⟩
theorem keying_step (ok : KeyingFits (m₀.got sid false) ∧ ∀ c, t = .keygen c → Sized c) (L y) (κ) :
    Played.step σ 0 sid (km sid t m₀ L) κ (.inr y) = Played.keeping κ ((km sid t m₀ L).step 0 sid (.inr y)) := by
  rw [km_step, ← Played.keying_eq σ 0 sid (km sid t m₀ L) sid t _ (.inr ok)]
  simp only [Played.step, km, set_runs]
theorem can_keying (H : Controls.Holds sid t s x D m₀) (sh : Short x) (sz : ∀ c, t = .keygen c → Sized c)
    {list : List In → Relay e₀ (Fin 21 → Fq)} {l nt} {P : List In × Auth × Vec 5 ℤ × Key → Config (Game σ) → Prop}
    (A : On c cmds notes 0 (km sid t m₀ []) w κ E (z, B)) (F : Fresh B (16 * sid + 1))
    (hl : ∀ c m B j, On c cmds notes 0 m w κ E (z, B) → B.leave 0 = some (place sid t (view₂ x D)).at → B.Passes bad (place sid t (view₂ x D)).at →
      Fresh B j → Can g (list (view₂ x D)) c fun r c' => r = l ∧ ∃ B', B'.leave 0 = some (place sid t (view₂ x D)).at ∧
        B'.Passes bad (place sid t (view₂ x D)).at ∧ Fresh B' j ∧ On c' cmds notes 0 m w' κ E (z', B'))
    (last : ∀ B, B.leave 0 = some (place sid t (view₅ g sid t s x D)).at ∧ B.Passes bad (place sid t (view₅ g sid t s x D)).at →
      Run0 e₀ g 0 ((km sid t m₀ (.committed :: view₅ g sid t s x D)).keying 0 sid sid t
        (.listed (fun j => if j = 0 then l + own g sid t x m₀ else 0) :: .committed :: view₅ g sid t s x D)) z' B =
      .pure (((none, nt), m'), z', seen B (place sid t (view₅ g sid t s x D)).at))
    (fin : ∀ c' B', B'.Passes bad (place sid t (view₅ g sid t s x D)).at → Fresh B' (16 * sid + 16) →
      On c' cmds (nt.map (0, sid, ·) ++ notes) 0 m' w' κ E (z', B') →
      P (.listed (fun j => if j = 0 then l + own g sid t x m₀ else 0) :: view₅ g sid t s x D, D, dqOf D (conv x).1,
        keyOf x.sd (tt g t s x)) c') :
    Can g (rest sid t list (Field.load.of D + Field.conv.of (conv x))) c P := by
  have ok : KeyingFits (m₀.got sid false) ∧ ∀ c, t = .keygen c → Sized c := ⟨fits_of H.keying H.wide sh, sz⟩
  have e₁ : (Field.load.of D + Field.conv.of (conv x)) .load = D := by
    rw [Pi.add_apply, Field.of_self, show Field.conv.of (conv x) .load = 0 from Pi.single_eq_of_ne (by decide) _, add_zero]
  have e₂ : (Field.load.of D + Field.conv.of (conv x)) .conv = conv x := by
    rw [Pi.add_apply, Field.of_self, show Field.load.of D .conv = 0 from Pi.single_eq_of_ne (by decide) _, zero_add]
  simp only [rest, e₁, e₂]
  refine .bind ((can_round (H.owns _) F rfl (can_pure A .inr (keying_step ok _ _) (k₁ H ..))).mono ?_)
  rintro _ _ ⟨rfl, B, F, A⟩
  simp only [Field.of_self, ungroup_group (n := 4) (m := 12) le_rfl]
  refine .bind ((can_vow A (H.owns _) F rfl rfl (keying_step ok _ _) (keying_step ok _ _) (k₂ H ..) (k₃ _)).mono ?_)
  rintro _ _ ⟨B, p, p', F, A⟩
  refine .bind ((hl _ _ _ _ A p p' F).mono ?_)
  rintro _ _ ⟨rfl, B, p, p', F, A⟩
  refine .bind ((can_round (H.owns _) (B₀ := seen B _) (F.mono (j' := 16 * sid + 4) (by omega)) rfl
    (can_pure A .inr (keying_step ok _ _) ((seen_of ⟨p, p'⟩).2 ▸ k₄ H _ _ (seen_of ⟨p, p'⟩).1))).mono ?_)
  rintro _ _ ⟨rfl, B, F, A⟩
  have o : ((if t.gen then some (sid, x.sd, own g sid t x m₀) else none).map (·.2.2)).getD 0 = own g sid t x m₀ := by
    unfold own; split_ifs <;> rfl
  simp only [Field.of_self, ungroup_group (n := 7) (m := 21) le_rfl, leftInverse_invFun slotsAt_injective _, o]
  refine .bind ((can_vow A (H.owns _) F rfl rfl (keying_step ok _ _) (keying_step ok _ _) (k₅ H ..) (k₃ _)).mono ?_)
  rintro _ _ ⟨B, p, p', F, A⟩
  refine .bind ((can_pure A .inr (keying_step ok _ _) ((congrArg (Run0 e₀ g 0 · _ _) (km_step ..)).trans (last _ ⟨p, p'⟩))).mono
    fun _ _ ⟨_, A⟩ => .pure ?_)
  exact fin _ (seen B _) p' (F.mono (by omega)) A
/-- The first step of a session takes the code's step once the fetched values fit. -/
theorem first_step {k k' : Option Machine → Machine.Result} {y r} (sz : ∀ c, t = .keygen c → Sized c)
    (hk : ∀ m, k (some m) = m.keying 0 sid sid t [] ∧ k' (some m) = Played.keying σ 0 sid m sid t []) (h0 : k' none = k none)
    (hr : r ∈ (lawWith (host e₀ g 0) (m.fetch sid t false >>= k) y).support) (fit : KeyingFits (r.1.2.got sid false)) :
    r ∈ (lawWith (host e₀ g 0) (m.fetch sid t false >>= k') y).support := mem_swap hr fun a y' h => by
  rcases a with _ | a
  · exact h0
  rw [(hk a).1] at h ⊢
  have : r.1.2.got = a.got := always_mem (p := a.keying 0 sid sid t []) (q := fun y : _ × _root_.MoulinUnaided.Machine => y.2.got = a.got) (fun _ => rfl) h
  exact (hk a).2.trans (Played.keying_eq σ 0 sid a sid t [] (.inr ⟨this ▸ fit, sz⟩))
theorem sized (i) : Sized (com i) := ⟨by simp [com], by simp [com]⟩
theorem can_keygen (A : On c [] [] 0 .init .init κ E ((.empty, s), .init _)) (hx : x ∈ (law₀ s).support) (sh : Short x)
    (ok : Controls.Stores true true g s x) : Can g keygen c fun o c' => o = (key g s x, dqOf 0 (conv x).1) ∧ ∃ m B z, Fresh B 16 ∧
      Before s 0 z ∧ Holder m 0 0 (key g s x) x 0 ∧ On c' [cmd₀] [(0, 0, .key (key g s x))] 0 m .init κ E (z, B) := by
  have sz : ∀ c, gen = .keygen c → Sized c := fun _ e => by cases e; exact sized 0
  refine .bind ((can_name A 0 gen).mono fun _ _ A => .bind ?_)
  rw [keying_eq]
  obtain ⟨_, hr, z, K, rfl⟩ := drawn (start₀ (cov := true) (chk := true) (g := g) (s := s) (A := onBoard 0) (.init _)) hx
  refine .bind ((can_round (n := 0) (x := .inl cmd₀.2.2) (p := place 0 gen []) (owns₀ _) (fun _ _ _ => ⟨rfl, rfl, rfl, fun _ => id⟩) rfl
    (can_keep A (.inl nofun nofun) (fun _ => rfl) (first_step sz (fun _ => ⟨rfl, rfl⟩) rfl hr
      (fits_of holds₀.keying holds₀.wide sh)))).mono ?_)
  rintro _ _ ⟨rfl, B, F, A⟩
  refine can_keying holds₀ sh sz (w' := .init) (z' := z) (l := 0) A F (fun _ _ B _ A p p' F => .pure ⟨rfl, B, p, p', F, A⟩)
    (fun B p => (seen_of p).2 ▸ k₆ B z (seen_of p).1) fun c' B p F A => ?_
  rw [if_pos ok] at A
  exact .pure ⟨rfl, _, B, z, F, K, keyed_holder ok, A⟩
theorem join_step {k b} (L) (m₁ : _root_.MoulinUnaided.Machine) (κ) : Played.step σ 2 1 (m₁.set 1 (Run.joining 1 t ⟨k, com 2⟩ b)) κ (.inr (.view L)) =
    Played.keeping κ ((m₁.set 1 (Run.joining 1 t ⟨k, com 2⟩ b)).step 2 1 (.inr (.view L))) := by
  simp only [Played.step, _root_.MoulinUnaided.Machine.step, set_runs]
  rw [Played.join_eq σ 1 _ 1 t _ b L (.inr (sized 2))]
theorem can_reshare {k χ y} (A : On c [cmd₀] notes 0 m .init κ E (z, B)) (F : Fresh B 16) (K : Before s 0 z)
    (H : Holder m 0 0 k x 0) (hM : x.M = authOf s χ) (hs : size s.1 ≤ 4) (hy : y ∈ law₁.support) (short : Short y) :
    Can g (reshare k) c fun o c' => o = (authOf s χ - y.M, dqOf (authOf s χ - y.M) (conv y).1) ∧
      ∃ m m' B z, Fresh B 32 ∧ Before s 1 z ∧ Idle m 1 ∧ Holder m 2 1 k y (authOf s χ - y.M) ∧
        On c' (moves k) ((2, 1, .key k) :: notes) 2 m m' κ E (z, B) := by
  obtain ⟨b, s'⟩ := z
  obtain rfl : s' = s := K.key
  refine .bind ((can_name A 1 _).mono fun _ _ A => .bind ((can_pure (m' := new₀ k) (o := none) (l := []) (x := .inl (cmd₁ k true)) A.up
    (.inl (by simp) nofun) (fun _ => rfl) rfl).mono fun _ _ ⟨_, A⟩ => .bind ?_))
  rw [keying_eq]
  obtain ⟨_, hr, ⟨b, s''⟩, ⟨K, may, f, hf, hd⟩, rfl⟩ := drawn (start₁ (cov := true) (chk := true) (g := g) (A := onBoard 0) B K H hM) hy
  obtain rfl : s'' = s' := K.key
  have held : ∃ x ∈ m.stored 0, x.hold = ⟨k, com 0⟩ := let ⟨_, e, _⟩ := H.stored; ⟨_, e, rfl⟩
  simp only [_root_.MoulinUnaided.Machine.step, _root_.MoulinUnaided.Machine.start, if_pos held] at hr
  refine .bind ((can_round (n := 1) (x := .inl (cmd₁ k false)) (p := place 1 (move₁ k) []) (owns₁ _ _) F rfl
    (can_keep A.down (.inl (by simp [begun]) nofun) (fun κ => congrArg (Played.keeping κ) (if_pos held))
      (first_step nofun (fun _ => ⟨rfl, rfl⟩) rfl hr (fits_of (holds₁ H hM y).keying (holds₁ H hM y).wide short)))).mono ?_)
  rintro _ _ ⟨rfl, B, F, A⟩
  have seen₂ {B : Board rounds} {a} (p : B.Passes bad a) := seen_of (B := (B.look bad (.offer 2 (some (a, 0)) (some a))).2) (i := 2)
    ⟨by simp [Board.look], p⟩
  refine can_keying (holds₁ H hM y) short nofun (w' := new₁ true true k (f 2)) (z' := (b.give 2 1 true f, s''))
    (l := listing (W0 g 1 y) (Controls.dealt y).2) A F
    (fun _ _ B _ A p p' F => ?_) (fun B p => (seen_of p).2 ▸ r₆ B _ (seen_of p).1) fun c' B p F A => ?_
  · exact .bind ((can_offer A 2 _).mono fun _ _ A => (can_pure A.up .inr (join_step _ _) (join₁ _ may hf hd (seen₂ p').1)).mono fun _ _ h =>
      ⟨h.1, _, by simpa [seen, Board.look] using p, by exact p', by exact F, (seen₂ p').2 ▸ h.2.down⟩)
  refine .bind (.bind ((can_offer A 2 _).mono fun _ _ A => (can_pure A.up .inr (join_step _ _) (join₂ _ _ hs short (seen₂ p).1)).mono
    fun _ _ h => .pure ⟨rfl, _, _, _, _, by exact F, K.give, (new₂_facts hd).1, (new₂_facts hd).2, (seen₂ p).2 ▸ h.2⟩))
end Refine.MoulinUnaided.Forced
