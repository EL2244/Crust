import MoulinUnaided.Proof.Joined.WireKeygen
import MoulinUnaided.Proof.Joined.PathSign
/-! # A batch, an attempt and the coordinator's last step on real messages, on shares that sum to the true values -/
noncomputable section
namespace MoulinUnaided.Joined.WirePath
open Common Common.Threshold Common.Channels Moulin Finset Classical Function Middle
open IdealSigner (Oracle)
open MoulinUnaided.Witness (caps table com set_set set_runs request pick0 pick_table sig0 accepts_table lift_zero)
open _root_.MoulinUnaided.Joined.Path (clean two two_zero upto Keyed keyOn keyOn_snd Tried hold bat m1 bm lm sm om got_1 got_0 stored_0 stored_1 bm_step om_step
  loaded_1 tr spot b₂ hints_any app_zero' cross_zero cmd pair1 first_0 first_1 weights admitted liftVec_neg phase_neg unpack_pack)
variable {f : Functions}

/-- A load, one attempt and the last step of party 0, which also coordinates. The relay goes on with the public part `pub` of the nonce. -/
def sign (key : Key) (pub : Vec 5 Fp × Vec 6 Fp) (msg : Bytes) : Stops f Unit := do
  let (_, _, d) ← round 1 (.inl (.other (.batch 1 0 {0, 1} .small))) .none
  let y := In.loaded (d .load) (d .dw)
  let e ← vow 1 y ⟨1, .batch 0 ⟨key, com⟩ {0, 1} .small, none, [y]⟩
  close 1 .go e
  let (_, _, w) ← round 2 (.inl (.sign (request key msg))) .none
  let (_, _, v) ← round 2 (.inr (.W (w .W))) .none
  let (_, _, s) ← round 2 (.inr (.v (v .v))) .none
  let (_, _, z) ← round 2 (.inr (.sum (s .masked))) .none
  let _ ← go 0 3 (.inl (.coordinate (request key msg))) .none; let _ ← go 0 3 (.inr (.last .small pub (w .W) (z .z))) .none

variable {s g : ℕ → Fetched} {x : Keying} {X : Batch} {i : ℕ} {ok : Prop} {e : (suite f).Proof} {b : Prep} (D : Auth) (dw : Slot → Fin 768 → Fp) (msg : Bytes)
theorem b₀ {N} (may : b.may clean i 1 (bat x) false = some N) (old : b.drawn 1 = some g) :
    Runs i ok e ((Path.held s x i).step i 1 (.inl (.other (.batch 1 0 {0, 1} .small)))) b [] (((none, []), bm s g x i []), b.give i 1 false g,
      [.send (Place.at ⟨1, bat x, none, []⟩) ((g i).batch.first ((bat x).weight Fp i • (s i).dealt.1) fun a => packed 0 ((g i).lifted ((bat x).first i) .small a))]) := by
  simp only [Machine.step, Machine.start, stored_0, Option.elim]
  refine On.bind (a := (some (g i), b.give i 1 false g, [])) (On.map (a := (some (g i), b.give i 1 false g, 0)) ?_ _) ?_
  · simp only [Prep.answer, may, old, Option.elim]; exact .pure _
  · refine Runs.of_eq (p := (m1 s g x i).batch i 1 1 (bat x) 0 (hold x) []) rfl ?_
    rw [got_1, show (m1 s g x i).sh 0 = (s i).dealt.1 by simp [Machine.sh, stored_1, got_0]]; rfl
theorem b₁ : Runs i ok e ((bm s g x i []).step i 1 (.inr (.loaded D dw))) b []
    (((none, []), bm s g x i [.loaded D dw]), b, [.commit (Place.at ⟨1, bat x, none, [.loaded D dw]⟩) ((g i).batch.check D)]) := by
  rw [bm_step]; refine .of_eq rfl ?_
  rw [show (bm s g x i []).got = (m1 s g x i).got from rfl, got_1, bm, set_set]; rfl
theorem b₃ (y : ok) (he : e.passes = some (Place.at ⟨1, bat x, none, [.loaded D dw]⟩)) :
    Runs i ok e ((bm s g x i [.committed, .loaded D dw]).step i 1 (.inr .go)) b []
      (((none, []), lm D dw s g x i), b, [.passes (Place.at ⟨1, bat x, none, [.loaded D dw]⟩)]) := by
  rw [bm_step]; refine run_passes y he (.of_eq rfl ?_)
  rw [bm, set_set]; rfl
theorem o₀ : Runs i ok e ((lm D dw s g x i).step i 2 (.inl (.sign (request (keyOn x) msg)))) b [] (((none, [.release []]), om D dw msg s g x i none []), b,
    [.follow 1, .send (spot D dw msg x []) (Field.W.of ((tr g x i).openW ((bat x).first i) (dw 0)))]) := by
  have : (lm D dw s g x i).step i 2 (.inl (.sign (request (keyOn x) msg))) = (sm D dw s g x i).online i 2 1 0 msg none [] :=
    if_pos ⟨⟨_, loaded_1 (f := s) (g := g) (x := x) (i := i) D dw, rfl, rfl⟩, id⟩
  rw [this, Machine.online, loaded_1]
  refine .of_eq rfl ?_
  rw [show (sm D dw s g x i).got = (m1 s g x i).got from rfl, got_1]; rfl
theorem o₁ (W) (hW : unpack W + (tr g x i).pub = 0) : Runs i ok e ((om D dw msg s g x i none []).step i 2 (.inr (.W W))) b []
    (((none, []), om D dw msg s g x i (pick0 0) [.W W]), b, [.send (spot D dw msg x [.W W]) (Field.v.of
      (∑ k, vCoef Size.small.row (pick0 0).c D.1 k * (tr g x i).test k + if (bat x).first i then vConst Size.small.row (pick0 0).c D.1 else 0))]) := by
  refine runs_law.2 (Witness.mem_of_eq ?_)
  rw [om_step, Machine.online, show (om D dw msg s g x i none []).loaded 1 = _ from loaded_1 (f := s) (g := g) (x := x) (i := i) D dw]
  refine (law_then (law_ora (g := table) (fun _ _ => rfl) ..) _).trans ((law_then (law_digest (g := table) (fun _ _ => rfl) ..) _).trans ?_)
  simp only [Attempt.openV, LawfulMonad.bind_assoc, pure_bind]
  refine (law_then (law_pick (g := table) (fun _ _ => rfl) ..) _).trans ?_
  rw [show (om D dw msg s g x i none []).got = (m1 s g x i).got from rfl, got_1, show table (.expandA (hold x).key.1) = 0 from rfl,
    show (bat x).size = .small from rfl, hW, pick_table, ← fixed_serve]
  simp only [Option.map, om, set_set]
  rfl
theorem o₂ (W v p) : Runs i ok e ((om D dw msg s g x i (some p) [.W W]).step i 2 (.inr (.v v))) b []
    (((none, []), om D dw msg s g x i (some p) [.v v, .W W]), b, [.send (spot D dw msg x [.v v, .W W])
      (Field.masked.of ((tr g x i).openCheck Size.small.row D.1 p.c (dw 0) W v))]) := by
  rw [om_step, Machine.online, show (om D dw msg s g x i _ _).loaded 1 = _ from loaded_1 (f := s) (g := g) (x := x) (i := i) D dw]
  refine .of_eq rfl ?_
  rw [show (om D dw msg s g x i _ _).got = (m1 s g x i).got from rfl, got_1, om, set_set]; rfl
theorem o₃ (W v σ p) (h : (s i).dealt.2 = 0) (h' : (g i).pads.2 = 0) :
    Runs i ok e ((om D dw msg s g x i (some p) [.v v, .W W]).step i 2 (.inr (.sum σ))) b [] (((none, []), (sm D dw s g x i).set 2 none), b,
      [.send (spot D dw msg x [.sum σ, .v v, .W W]) (Field.z.of ((tr g x i).respond p.c 0 σ))]) := by
  have sq : (om D dw msg s g x i (some p) [.v v, .W W]).sq 0 = 0 := by
    simp [Machine.sq, show (om D dw msg s g x i (some p) [.v v, .W W]).stored 0 = _ from stored_1 (f := s) (g := g) (x := x) (i := i),
      show (om D dw msg s g x i _ _).got = (m1 s g x i).got from rfl, got_0, h, modq_zero]
  rw [om_step, Machine.online, show (om D dw msg s g x i _ _).loaded 1 = _ from loaded_1 (f := s) (g := g) (x := x) (i := i) D dw]
  refine .of_eq rfl (Prod.ext (Prod.ext rfl (set_set ..)) (Prod.ext rfl (congrArg (fun v => [Act.send _ (Field.z.of v)]) ?_)))
  rw [sq, show (om D dw msg s g x i _ _).got = (m1 s g x i).got from rfl, got_1, h', smul_zero, add_zero]; rfl
theorem g₁ {key : Key} (hk : key.2 = Witness.key0.2) (m : Machine) (pub W Z) (hW : unpack W + pubDigits .small 0 pub = 0)
    (hZ : Moulin.reduce Z + liftVec Size.small.lift₁ pub.1 0 = 0) :
    Runs 0 ok e (m.gather 3 key msg .small pub W Z) b [] (((none, [.signature (sig0 (pick0 0).offset)]), m.set 3 none), b, []) := by
  refine runs_law.2 (Witness.mem_of_eq ?_)
  refine (law_then (law_ora (g := table) (fun _ _ => rfl) ..) _).trans ((law_then (law_digest (g := table) (fun _ _ => rfl) ..) _).trans
    ((law_then (law_pick (g := table) (fun _ _ => rfl) ..) _).trans ?_))
  rw [show table (.expandA key.1) = 0 from rfl, hW, pick_table]
  refine (law_then (law_plain (g := table) (fun _ _ => rfl) (noDraw_assemble _ _ _ _ _ _ _) (plain_assemble _ _ _ _ _ _ _) _) _).trans ?_
  simp only [assemble, hW, hZ, zero_add, hk, hints_any, Hop.eval_bind, Hop.eval_pure]
  exact congrArg (fun o : Option Sig => PMF.pure (((none, o.toList.map (Note.signature (τ := τ))), m.set 3 none), b, ([] : Said)))
    (if_pos (accepts_table msg (blank table) (ora <| .hash ·) (fun _ => rfl) _ _))
theorem summed {w : Log (Real J (suite f))} {key n y} {L : List In} (h : Answered w n (L.head?.elim (.inl (.sign (request key msg))) .inr) y) :
    Witness.padded w id (fun _ => n) (request key msg) L y := by
  obtain ⟨z, z', e, a, a'⟩ := h
  refine ⟨pick z z', e.trans (sum_pair (f := pick z z') zero_ne_one).symm, fun i hi => ?_⟩
  obtain rfl | rfl : i = 0 ∨ i = 1 := by simpa [request] using hi
  exacts [a, a']
theorem chained {sum : List In → Val → Prop} {W Z w v s z} (h₁ : sum [] w) (e : W = w .W) (h₂ : sum [.W W] v) (h₃ : sum [.v (v .v), .W W] s)
    (h₄ : sum [.sum (s .masked), .v (v .v), .W W] z) (e' : Z = z .z) : Witness.Chained sum W Z := ⟨w, v, s, z, h₁, e, h₂, h₃, h₄, e'⟩
theorem can_sign (K : Keyed s x) (T : Tried g X) {u : Rest} (hl : u.2.1 1 0) {c : Cfg f} {N l H notes}
    (hn : b.named 1 = some (bat x, N)) (hd : b.drawn 1 = some g) (hf : ∀ i, (i, 1, false) ∉ b.fetched) (B : Both l H 16)
    (A : At (cmd x msg) u c (upto 1) notes (two (Path.held s x 0) (Path.held s x 1)) l b) (fresh : ∀ y, (0, 3, y) ∉ notes) :
    Goes (sign (keyOn x) ((g 0).pub 0) msg) c fun _ c' => (∃ k, Told (cmd x msg) c'.log (update (upto 3) 0 4)
      ((0, 3, .signature (sig0 k)) :: (1, 2, .release []) :: (0, 2, .release []) :: notes)) ∧
      Witness.Built c'.log (·, .none) (fun i => (c'.state i).1.1) (fun _ _ _ => Witness.padded c'.log id (fun _ => 2) (request (keyOn x) msg)) 0
        ⟨hold x, 0, 3⟩ (request (keyOn x) msg) := by
  have one := Path.one (x := x) msg
  let y := X.tries 0; let ρ := Size.small.row; let pub := (g 0).pub 0
  have l₀ : (g 0).lifted true .small 0 = (-liftVec Size.small.lift₁ pub.1 0, -liftVec Size.small.lift₂ pub.2 0) := by
    rw [Fetched.lifted, T.nonce.1, (T.rest 0 (by omega)).1]; exact Prod.ext (liftVec_neg ..) (liftVec_neg ..)
  have l₁ : (g 1).lifted false .small 0 = 0 := by
    rw [Fetched.lifted, T.nonce.2, (T.rest 1 le_rfl).1]; exact Prod.ext (funext fun _ => lift_zero _) (funext fun _ => lift_zero _)
  let W : Fin 768 → Fp := packed 0 ((g 0).lifted true .small 0)
  have hW : unpack W + pubDigits .small 0 pub = 0 := by
    simp only [W, packed, l₀, unpack_pack, pubDigits, app_zero', zero_add]; exact phase_neg _
  have mw : ((g 0).batch.2.2 0).2.2 + ((g 1).batch.2.2 0).2.2 = y.mw := congrArg (·.2.2) T.first
  have ts : ((g 0).batch.2.2 0).2.1 + ((g 1).batch.2.2 0).2.1 = y.test ρ X.M.1 := congrArg (·.2.1) T.first
  have rs : ((g 0).batch.2.2 0).1 + ((g 1).batch.2.2 0).1 = ((X.total ρ).2.2 0).1 := congrArg (·.1) T.first
  refine (can_round A one (.inl ⟨rfl, rfl⟩) (by exact trivial) (pair1 _ _) rfl B (b₀ (N := N) (by simp [Prep.may, hn, hf, clean, Task.S]) hd)
    (b₀ (N := N) (g := g) (by simp [Prep.may, Prep.give, hn, hf, clean, Task.S]) (by simp [Prep.give]))).then ?_
  rintro _ c ⟨rfl, -, l, B, A⟩
  rw [first_0, first_1, (K.wide 0 (by omega)).2, (K.wide 1 le_rfl).2]
  generalize e : (g 0).batch.first _ _ + (g 1).batch.first _ _ = d
  have hD : d .load = x.M - X.M := by
    simp only [← e, BatchShare.first, Pi.add_apply, Field.of_self, Field.of_ne (show Field.load ≠ .dw by decide), add_zero]
    rw [← add_sub_add_comm, ← add_smul, weights, one_smul, T.load]
  have hw : d .dw 0 = W - y.mw := by
    simp only [← e, BatchShare.first, Pi.add_apply, Field.of_self, Field.of_ne (show Field.dw ≠ .load by decide), zero_add, l₁,
      Witness.packed_zero]
    rw [← mw]; abel
  dsimp only
  generalize d .load = D at hD
  generalize d .dw = dw at hw
  have hD₁ : D.1 = -X.M.1 := by rw [hD, Prod.fst_sub, K.key, zero_sub]
  refine (can_vow A one rfl (pair1 _ _) rfl rfl B (by
    rw [← BatchShare.check_add, BatchShare.check, Prod.snd_add, Prod.fst_add, T.rows]
    refine (Batch.check_total X ρ D).trans (sum_eq_zero fun j _ => ?_)
    simp [keyError, hD, K.key, K.tag]) (b₁ D dw) (b₁ D dw) (b₂ _) (b₂ _)).then ?_
  rintro e c ⟨l, H, R, A⟩
  refine (can_end A one rfl R (fun _ => b₃ D dw) fun _ => b₃ D dw).then ?_
  rintro _ c ⟨l, B, A⟩
  refine (can_follow (j := 25) A one (.inl ⟨rfl, rfl⟩) (by exact hl) (pair1 _ _) rfl (B.mono (show 17 + 1 ≤ 25 by decide)) (o₀ D dw msg) (o₀ D dw msg)).then ?_
  rintro _ c ⟨rfl, ⟨-, r₁⟩, l, H, B, A⟩
  have eW : (tr g x 0).openW ((bat x).first 0) (dw 0) + (tr g x 1).openW ((bat x).first 1) (dw 0) = W := by
    simp only [Attempt.openW, Fetched.attempt, first_0, first_1, hw, if_true, Bool.false_eq_true, if_false, ← mw]; abel
  simp only [← Field.of_add, Field.of_self, eW] at r₁ ⊢
  refine (can_round A one (.inr ⟨rfl, rfl⟩) (by exact trivial) (pair1 _ _) rfl B (o₁ D dw msg W hW)
    (o₁ D dw msg W (by rw [← hW]; exact congrArg (unpack W + pubDigits _ _ ·) T.pub))).then ?_
  rintro _ c ⟨rfl, ⟨s₂, r₂⟩, l, B, A⟩
  generalize pick0 0 = p at A r₂ ⊢
  have eV : (∑ k, vCoef ρ p.c D.1 k * (tr g x 0).test k + if (bat x).first 0 then vConst ρ p.c D.1 else 0) +
      (∑ k, vCoef ρ p.c D.1 k * (tr g x 1).test k + if (bat x).first 1 then vConst ρ p.c D.1 else 0) =
      vConst ρ p.c D.1 + ∑ k, vCoef ρ p.c D.1 k * y.test ρ X.M.1 k := by
    simp only [first_0, first_1, if_true, Bool.false_eq_true, if_false, add_zero, ← ts, Fetched.attempt, Pi.add_apply, mul_add, sum_add_distrib]
    ring
  have v41 : vConst ρ p.c D.1 + ∑ k, vCoef ρ p.c D.1 k * y.test ρ X.M.1 k = 2 ^ 41 := by
    have gm : D.1.gamma = -X.M.1.gamma := by
      rw [eq_neg_iff_add_eq_zero, ← KeyVec.gamma_add, hD₁, neg_add_cancel]; exact funext fun _ => congrFun ungroup_zero _
    simp [vConst, Fintype.sum_sum_type, Try.test, y, T.vals.1, T.vals.2.1, T.vals.2.2, gm, modP, cross_zero, vCoef]
    norm_num
  simp only [← Field.of_add, Field.of_self, ρ, eV] at r₂ ⊢
  refine (can_round A one (.inr ⟨rfl, rfl⟩) (by exact trivial) (pair1 _ _) rfl B (o₂ D dw msg _ _ _) (o₂ D dw msg _ _ _)).then ?_
  rintro _ c ⟨rfl, ⟨s₃, r₃⟩, l, B, A⟩
  have eM (v) (hv : v = vConst ρ p.c D.1 + ∑ k, vCoef ρ p.c D.1 k * y.test ρ X.M.1 k) :
      (tr g x 0).openCheck ρ D.1 p.c (dw 0) W v + (tr g x 1).openCheck ρ D.1 p.c (dw 0) W v = -y.Δ.2.1 := by
    have z : y.errors ρ X.M.1 D.1 p.c (W - dw 0) v = 0 := (Try.errors_eq_zero ..).2
      ⟨by rw [hw, sub_sub_cancel], hv, by rw [hv, v41, T.vals.2.2]; exact admitted⟩
    simp only [Attempt.openCheck, Fetched.attempt]
    rw [← Cover.masked_add, rs, Batch.masked_total, z]; simp [y]
  simp only [← Field.of_add, Field.of_self, ρ, eM _ rfl] at r₃ ⊢
  refine (can_round A one (.inr ⟨rfl, rfl⟩) (by exact trivial) (pair1 _ _) rfl B
    (o₃ D dw msg _ _ _ _ (congrArg Prod.snd (K.wide 0 (by omega)).2) (T.rest 0 (by omega)).2)
    (o₃ D dw msg _ _ _ _ (congrArg Prod.snd (K.wide 1 le_rfl).2) (T.rest 1 le_rfl).2)).then ?_
  rintro _ c ⟨rfl, ⟨s₄, r₄⟩, l, B, A⟩
  have eZ : Moulin.reduce ((tr g x 0).respond p.c 0 (-y.Δ.2.1) + (tr g x 1).respond p.c 0 (-y.Δ.2.1)) + liftVec Size.small.lift₁ pub.1 0 = 0 := by
    simp only [Attempt.respond, Fetched.attempt, first_0, first_1, l₀, l₁, scale_zero, add_zero, Prod.fst_zero]
    rw [add_add_add_comm, ← Cover.shares_cover_add, rs, Batch.cover_total, add_neg_cancel, Cover.cover_zero, add_zero,
      show embed 0 = 0 from funext fun _ => by simp [embed], add_zero, reduce_embed, neg_add_cancel]
  simp only [← Field.of_add, Field.of_self] at r₄ ⊢
  refine (can_go (x := .inl (.coordinate (request (keyOn x) msg))) (i := 0) (n := 3) (o := none) (nt := []) (acts := []) A one
    (.inl ⟨rfl, rfl, rfl⟩) trivial (.pure _) (.pure _) (.pure _)).then ?_
  rintro _ c₅ ⟨-, lg₅, A⟩
  refine (can_go (o := none) (nt := [.signature (sig0 (pick0 0).offset)]) (acts := [])
    (m' := (((sm D dw s g x 0).set 2 none).set 3 (Run.gathering (keyOn x) msg)).set 3 none) A one (.inr ⟨rfl, show 3 < 4 by decide⟩) (by exact trivial) (.pure _)
    (by simp only [update_self, two_zero, Machine.step, set_runs]; exact g₁ msg (keyOn_snd x) _ _ _ _ hW eZ) (.pure _)).then ?_
  rintro _ c₆ ⟨-, lg₆, A'⟩
  refine .pure ⟨⟨_, A'.told⟩, 1, 0, .small, pub, W,
    (tr g x 0).respond p.c 0 (-y.Δ.2.1) + (tr g x 1).respond p.c 0 (-y.Δ.2.1), rfl, fun y o nt σ m hσ => ?_, fun i hi _ => ?_⟩
  · rw [lg₆] at m
    rcases List.mem_cons.1 m with q | m
    · cases q; rw [add_zero]; rfl
    · simpa [fresh] using (A.told.noted 0 3 _).1 ⟨_, _, _, m, hσ⟩
  have s₆ : c.log.events ⊆ c₆.log.events := by rw [lg₆, lg₅]; exact fun _ m => .tail _ (.tail _ m)
  have chain := chained (sum := Witness.padded c₆.log id (fun _ => 2) (request (keyOn x) msg)) (summed msg (L := []) ((((r₁.mono s₂).mono s₃).mono s₄).mono s₆)) (Field.of_self ..).symm
    (summed msg (L := [_]) (((r₂.mono s₃).mono s₄).mono s₆)) (by rw [Field.of_self]; exact summed msg (L := [_, _]) ((r₃.mono s₄).mono s₆))
    (by rw [Field.of_self, Field.of_self]; exact summed msg (L := [_, _, _]) (r₄.mono s₆)) (Field.of_self ..).symm
  have hi : i = 0 ∨ i = 1 := by simpa [request] using hi
  refine ⟨⟨bat x, 1, 0, hold x, D, dw⟩, ?_, rfl, rfl, rfl, ?_, chain⟩ <;> simp only [(A'.state i).1] <;> rcases hi with rfl | rfl
  · exact loaded_1 (f := s) (g := g) (x := x) (i := 0) D dw
  · exact loaded_1 (f := s) (g := g) (x := x) (i := 1) D dw
  · exact congrArg (·.pub 0) (got_1 (f := s) (g := g) (x := x) (i := 0))
  · exact (congrArg (·.pub 0) (got_1 (f := s) (g := g) (x := x) (i := 1))).trans T.pub
end MoulinUnaided.Joined.WirePath
