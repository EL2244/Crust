import MoulinUnaided.Carries.Proof.Played.LaterKeygen
import MoulinUnaided.Proof.Played.LaterSign
/-! # A batch, an attempt and the coordinator's last step, and the later rounds as paths -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.OneKey.Played
open Common Common.Threshold Common.Channels Moulin Finset Classical Function MoulinUnaided.Joined MoulinUnaided.Played Middle
open IdealSigner (Oracle)
open _root_.MoulinUnaided.Keyed (Fine sig)
open MoulinUnaided.Witness (One set_set set_runs lift_zero)
open _root_.MoulinUnaided.Joined.Path (two two_zero upto Tried liftVec_neg phase_neg unpack_pack)
open _root_.MoulinUnaided.Joined.WirePath (Said)
variable {T : Tools G₃} {σ : Streams T} {s g : ℕ → Fetched} {me : Fetched} {x : Draw} {ω : Table} {X : Batch} {i old sid : ℕ} {ok : Prop} {e : T.suite.Proof} {b : Prep}

variable (D : Auth) (dw : Slot → Fin 768 → Fp) (msg : Bytes)
variable {p : Pick} (F : Fine ω x.A x.s msg p)
theorem GrewC.padded {w w' w'' : Log (WiredC T)} {y v key msg L} (h : GrewC w w' 2 y v) (up : w'.events ⊆ w''.events)
    (e : L.head?.elim (.inl (.sign (request key sid msg))) .inr = y) : Witness.padded w'' id (fun _ => 2) (request key sid msg) L v := by
  obtain ⟨-, a, a', rfl, ⟨_, _, _, m, q⟩, _, _, _, m', q'⟩ := h
  refine ⟨pick a a' 0, (sum_pair (f := pick a a' 0) zero_ne_one).symm, fun i hi => ?_⟩
  rcases mem_insert.1 hi with rfl | hi
  exacts [⟨_, _, _, up m, q.1.trans e.symm, q.2⟩, by obtain rfl := mem_singleton.1 hi; exact ⟨_, _, _, up m', q'.1.trans e.symm, q'.2⟩]
theorem can_signC (F : Fine σ.tab x.A x.s msg p) (ne : sid ≠ old) (K : Keyed s me x) (Y : Tried g X) {u : Rest T} (hl : u.2.1 sid 0) {c : CfgC T} {N l H notes}
    (hn : b.named sid = some (bat x old, N)) (hd : b.drawn sid = some g) (hf : ∀ i, (i, sid, false) ∉ b.fetched) (ok : σ.ok' ((sid, bat x old), 0, 1))
    (B : Both old l H 16) (h1 : H 1 = []) (A : AtC (cmd x old sid msg) u c (upto 1) notes (two (held old s x 0) (held old s x 1)) l b)
    (quiet : ∀ y, (0, 3, y) ∉ notes) : GetsC σ (signC (keyOn x) old sid ((g 0).pub 0) msg) c fun _ c' => ToldC (cmd x old sid msg) c'.log
      (update (upto 3) 0 4) ((0, 3, .signature (sig x.A x.s p)) :: (1, 2, .release []) :: (0, 2, .release []) :: notes) ∧
      TiedC c' ⟨hold x, 0, 3⟩ (request (keyOn x) sid msg) ∧ SharedC c' sid x.s := by
  have one := one (x := x) (old := old) (sid := sid) msg
  have fits (a L) : Fits σ ⟨sid, bat x old, a, L⟩ := ⟨.inl rfl, .inl rfl, ok⟩
  have out2 {M : Type} [AddCommGroup M] (a L) (y : M) : part2 (Place.at ⟨sid, bat x old, a, L⟩).2 y = 0 :=
    congrArg List.sum (if_neg (show 2 ∉ ({0, 1} : Finset ℕ) by decide))
  let y := X.tries 0; let ρ := Size.small.row; let pub := (g 0).pub 0
  have l₀ : (g 0).lifted true .small 0 = (-liftVec Size.small.lift₁ pub.1 0, -liftVec Size.small.lift₂ pub.2 0) := by
    rw [Fetched.lifted, Y.nonce.1, (Y.rest 0 (by omega)).1]; exact Prod.ext (liftVec_neg ..) (liftVec_neg ..)
  have l₁ : (g 1).lifted false .small 0 = 0 := by
    rw [Fetched.lifted, Y.nonce.2, (Y.rest 1 le_rfl).1]; exact Prod.ext (funext fun _ => lift_zero _) (funext fun _ => lift_zero _)
  let W : Fin 768 → Fp := packed x.A ((g 0).lifted true .small 0)
  have hW : unpack W + pubDigits .small x.A pub = 0 := by
    simp only [W, packed, l₀, unpack_pack, pubDigits]
    rw [← zero_sub (liftVec _ pub.1 0), app_sub, app_zero, zero_sub, ← neg_add]; exact phase_neg _
  have mw : ((g 0).batch.2.2 0).2.2 + ((g 1).batch.2.2 0).2.2 = y.mw := congrArg (·.2.2) Y.first
  have ts : ((g 0).batch.2.2 0).2.1 + ((g 1).batch.2.2 0).2.1 = y.test ρ X.M.1 := congrArg (·.2.1) Y.first
  have rs : ((g 0).batch.2.2 0).1 + ((g 1).batch.2.2 0).1 = ((X.total ρ).2.2 0).1 := congrArg (·.1) Y.first
  refine (can_roundC (v₂ := 0) A one (.inl ⟨rfl, rfl⟩) (by exact trivial) (fits _ _) (by simp [level, ne]) B (out2 _ _ _).symm
    (b₀ msg F (N := N) ne (by simp [Prep.may, hn, hf, Task.S]) hd)
    (b₀ msg F (N := N) (g := g) ne (by simp [Prep.may, Prep.give, hn, hf, Task.S]) (by simp [Prep.give]))).then ?_
  rintro _ c ⟨rfl, l, B, A, -⟩
  rw [out2, add_zero, first_0, first_1, (K.wide 0 (by omega)).2, (K.wide 1 le_rfl).2]
  generalize e : (g 0).batch.first _ _ + (g 1).batch.first _ _ = d
  have hD : d .load = x.M - X.M := by
    simp only [← e, BatchShare.first, Pi.add_apply, Field.of_self, Field.of_ne (show Field.load ≠ .dw by decide), add_zero]
    rw [← add_sub_add_comm, ← add_smul, weights Fp, one_smul, Y.load]
  have hw : d .dw 0 = W - y.mw := by
    simp only [← e, BatchShare.first, Pi.add_apply, Field.of_self, Field.of_ne (show Field.dw ≠ .load by decide), zero_add, l₁,
      Witness.packed_zero]
    rw [← mw]; abel
  dsimp only
  generalize d .load = D at hD
  generalize d .dw = dw at hw
  have hD₁ : X.M.1 + D.1 = keyVec x.s := by rw [hD, Prod.fst_sub, K.key, add_sub_cancel]; rfl
  refine (can_vowC A one rfl (fits _ _) (by simp [level, ne]) rfl B h1 (by
    rw [out2, add_zero, ← BatchShare.check_add, BatchShare.check, Prod.snd_add, Prod.fst_add, Y.rows]
    refine (Batch.check_total X ρ D).trans (sum_eq_zero fun j _ => ?_)
    have := keyError_true x.s x.M.2.1 D j
    rw [← K.key, hD, sub_sub_cancel] at this
    rw [hD, this, mul_zero]) (b₁ D dw) (b₁ D dw) (b₂ _) (b₂ _)).then ?_
  rintro ⟨e, _⟩ c ⟨l, H, R, -, -, A⟩
  refine (can_endC A one rfl R (fun _ => b₃ D dw) fun _ => b₃ D dw).then ?_
  rintro _ c ⟨l, B, A⟩
  refine (can_followC (j := 25) A one (.inl ⟨rfl, rfl⟩) (by exact hl) (fits _ _) rfl (by simp [level, ne]) (B.mono (show 16 + 1 + 1 ≤ 25 by decide))
    (o₀ D dw msg F) (o₀ D dw msg F)).then ?_
  rintro _ c₁ ⟨rfl, l, H, B, A, G₁⟩
  have eW : (tr g x old 0).openW ((bat x old).first 0) (dw 0) + (tr g x old 1).openW ((bat x old).first 1) (dw 0) = W := by
    simp only [Attempt.openW, Fetched.attempt, first_0, first_1, hw, if_true, Bool.false_eq_true, if_false, ← mw]; abel
  simp only [← Field.of_add, Field.of_self, eW, sub_zero] at G₁ ⊢
  refine (can_roundC (v₂ := 0) A one (.inr ⟨rfl, rfl⟩) (by exact trivial) (fits _ _) (by simp [level, ne]) B (out2 _ _ _).symm (o₁ D dw msg F W hW)
    (o₁ D dw msg F W (by rw [← hW]; exact congrArg (unpack W + pubDigits _ _ ·) Y.pub))).then ?_
  rintro _ c₂ ⟨rfl, l, B, A, G₂⟩
  have eV : (∑ k, vCoef ρ p.c D.1 k * (tr g x old 0).test k + if (bat x old).first 0 then vConst ρ p.c D.1 else 0) +
      (∑ k, vCoef ρ p.c D.1 k * (tr g x old 1).test k + if (bat x old).first 1 then vConst ρ p.c D.1 else 0) =
      vConst ρ p.c D.1 + ∑ k, vCoef ρ p.c D.1 k * y.test ρ X.M.1 k := by
    simp only [first_0, first_1, if_true, Bool.false_eq_true, if_false, add_zero, ← ts, Fetched.attempt, Pi.add_apply, mul_add, sum_add_distrib]
    ring
  have v41 : vConst ρ p.c D.1 + ∑ k, vCoef ρ p.c D.1 k * y.test ρ X.M.1 k =
      (linearForm p.c (cross .small 0 x.s) (gram .small x.s) : ℤ) + 2 ^ 41 := by
    rw [Try.sum_test y (Size.scales .small) p.c hD₁, Y.vals.1, Y.vals.2.1, Y.vals.2.2, add_zero]; norm_num; rfl
  simp only [out2, add_zero, ← Field.of_add, Field.of_self, ρ, eV, sub_zero] at G₂ ⊢
  refine (can_roundC (v₂ := 0) A one (.inr ⟨rfl, rfl⟩) (by exact trivial) (fits _ _) (by simp [level, ne]) B (out2 _ _ _).symm
    (o₂ D dw msg F _ _) (o₂ D dw msg F _ _)).then ?_
  rintro _ c₃ ⟨rfl, l, B, A, G₃⟩
  have eM (v) (hv : v = vConst ρ p.c D.1 + ∑ k, vCoef ρ p.c D.1 k * y.test ρ X.M.1 k) :
      (tr g x old 0).openCheck ρ D.1 p.c (dw 0) W v + (tr g x old 1).openCheck ρ D.1 p.c (dw 0) W v = -y.Δ.2.1 := by
    have z : y.errors ρ X.M.1 D.1 p.c (W - dw 0) v = 0 := (Try.errors_eq_zero ..).2
      ⟨by rw [hw, sub_sub_cancel], hv, by rw [hv, v41, Y.vals.2.2]; exact F.gate⟩
    simp only [Attempt.openCheck, Fetched.attempt]
    rw [← Cover.masked_add, rs, Batch.masked_total, z]; simp [y]
  simp only [out2, add_zero, ← Field.of_add, Field.of_self, ρ, eM _ rfl, sub_zero] at G₃ ⊢
  refine (can_roundC (v₂ := 0) A one (.inr ⟨rfl, rfl⟩) (by exact trivial) (fits _ _) (by simp [level, ne]) B (out2 _ _ _).symm
    (o₃ D dw msg F ne _ _ _ (congrArg Prod.snd (K.wide 0 (by omega)).2) (Y.rest 0 (by omega)).2)
    (o₃ D dw msg F ne _ _ _ (congrArg Prod.snd (K.wide 1 le_rfl).2) (Y.rest 1 le_rfl).2)).then ?_
  rintro _ c₄ ⟨rfl, l, B, A, G₄⟩
  let Z (i : ℕ) := (tr g x old i).respond p.c ((bat x old).weight Fq i • modq x.s.1) (-y.Δ.2.1)
  have eZ : Moulin.reduce (Z 0 + Z 1) + liftVec Size.small.lift₁ pub.1 0 = scale p.c (modq x.s.1) := by
    have two (a b : Vec 5 Fq) : Moulin.reduce (embed a + embed b) = a + b := by
      simpa [add_comm] using response_adds Bool (fun x => if x then b else a) (by simp)
    simp only [Z, Attempt.respond, Fetched.attempt, first_0, first_1, l₀, l₁, Prod.fst_zero, zero_add]
    rw [add_add_add_comm, ← Cover.shares_cover_add, rs, Batch.cover_total, add_neg_cancel, Cover.cover_zero, add_zero, two, add_assoc (-_),
      ← scale_add, ← add_smul, weights Fq, one_smul, neg_add_cancel_comm]
  simp only [out2, add_zero, ← Field.of_add, Field.of_self, sub_zero] at G₄ ⊢
  refine (can_goC (x := .inl (.coordinate (request (keyOn x) sid msg))) (i := 0) (n := 3) (o := none) (nt := []) (acts := []) (by decide) A one
    (.inl ⟨rfl, rfl, rfl⟩) trivial (.ret _ _) (.pure _) (.ret _ _)).then fun _ c₅ ⟨_, w₅, A⟩ => ?_
  refine (can_goC (o := none) (nt := [.signature (sig x.A x.s p)]) (acts := []) (by decide)
    (m' := (((sm s g x 0 old sid D dw).set 2 none).set 3 (Run.gathering (keyOn x) msg)).set 3 none) A one (.inr ⟨rfl, show 3 < 4 by decide⟩)
    (by exact trivial) (.ret _ _) (by simp only [update_self, two_zero, Machine.step, set_runs]; exact g₁ msg F _ _ _ _ hW eZ) (.ret _ _)).then ?_
  rintro _ c₆ ⟨-, w₆, A'⟩
  have sq (i) (hi : i ≤ 1) : (sm s g x i old sid D dw).sq old = modq x.s.1 := by
    rw [Machine.sq, show (sm s g x i old sid D dw).stored old = some ⟨hold x, false, 0, x.s.1⟩ from stored_0 (s := s) (i := i),
      show (sm s g x i old sid D dw).got = (m1 s g x i old sid).got from rfl]
    simp [got_0 ne, (K.wide i hi).2]
  refine .pure ⟨A'.told, ⟨sid, 0, .small, pub, W, Z 0 + Z 1, rfl, fun y' out nt s m hs => ?_, fun i hi _ => ?_⟩, _,
    by rw [(A'.state 0).1]; exact loaded_1 (s := s) (g := g) (i := 0) D dw, ?_⟩
  rotate_right
  · rw [sum_pair zero_ne_one, (A'.state 0).1, (A'.state 1).1]
    exact (congrArg₂ (_ • · + _ • ·) (sq 0 (by omega)) (sq 1 le_rfl)).trans (by rw [← add_smul, weights Fq, one_smul])
  · rw [w₆] at m
    rcases List.mem_cons.1 m with e | m
    · cases e; rw [add_zero]; rfl
    · simpa [quiet] using (A.told.noted 0 3 _).1 ⟨_, _, _, m, hs⟩
  have up : c₄.log.events ⊆ c₆.log.events := by rw [w₆, w₅]; exact fun _ m => .tail _ (.tail _ m)
  have st : (c₆.state i).1.1.loaded = (sm s g x i old sid D dw).loaded ∧ (c₆.state i).1.1.got = (m1 s g x i old sid).got := by
    rw [(A'.state i).1]
    rcases mem_insert.1 hi with rfl | hi
    exacts [⟨rfl, rfl⟩, by obtain rfl := mem_singleton.1 hi; exact ⟨rfl, rfl⟩]
  have up₃ := List.Subset.trans G₄.1 up; have up₂ := List.Subset.trans G₃.1 up₃
  refine ⟨_, st.1 ▸ loaded_1 D dw, rfl, rfl, rfl, ?_, _, _, _, _, G₁.padded (List.Subset.trans G₂.1 up₂) rfl, (Field.of_self .W _).symm,
    G₂.padded up₂ rfl, G₃.padded up₃ (by rw [Field.of_self]; rfl), G₄.padded up (by rw [Field.of_self]; rfl), (Field.of_self .z _).symm⟩
  rw [st.2, got_1]
  rcases mem_insert.1 hi with rfl | hi
  exacts [rfl, by obtain rfl := mem_singleton.1 hi; exact Y.pub]
theorem laterC : LaterC := fun T σ old => by
  refine ⟨fun f x st N => Tame N ∧ ∃ l H, Both old l H 16 ∧ H 1 = [] ∧ ∀ i, (st i).1.1 = two (held old f x 0) (held old f x 1) i ∧ (st i).2 = l i ∧
    ∀ n < upto 1 i, n ∈ (st i).1.2, fun c f me x u b live coins N _ _ F told st sh K hn hd hf ok => ?_,
    fun c f me x g X sid msg notes u b live coins N _ F ne told ⟨t, l, H, B, h1, st⟩ sh K Y hl hn hd hf ok quiet =>
      can_signC msg F ne K Y (u := (u, live, coins)) hl hn hd hf ok B h1 ⟨told, st, sh, t⟩ quiet⟩
  refine (can_keygenC (u := (u, live, coins)) F K (one (x := x) (old := old) (sid := 0) []) rfl hn hd hf ok
    ⟨told _, fun i => by rw [st]; exact ⟨rfl, rfl, fun n h => by simp [upto] at h⟩, by rw [sh], by rw [sh]; exact ⟨nofun, rfl⟩⟩).mono ?_
  rintro _ c ⟨rfl, l, H, B, h1, A⟩
  refine ⟨rfl, fun sid msg => ⟨A.told.corrupt, fun i n t => (A.told.started i n t).trans (and_congr_right fun h => ?_), A.told.noted⟩,
    ⟨A.tame, l, H, B, h1, A.state⟩, A.shared⟩
  obtain rfl : n = 0 := by unfold upto at h; split_ifs at h <;> omega
  rfl
end MoulinUnaided.OneKey.Played
