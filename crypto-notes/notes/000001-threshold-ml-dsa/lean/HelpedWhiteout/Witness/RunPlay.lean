import HelpedWhiteout.Witness.RunSteps
/-! # The whole honest run on fixed oracles -/
noncomputable section
namespace HelpedWhiteout.Wit
open Common Common.Hop Classical Finset Function
variable {G : Setting} {g : (x : Point G) → x.Ans} {M S : Finset (Party G)}

/-- How the run ends, for the hash `H`, the first part `s₁` of the key and some pieces `y`. -/
def Ends (H : Bytes → Out) (pk : PK) (s₁ : Vec 5 ℤ) (M S : Finset (Party G)) (msg : Bytes) (f : Output 1) (s : Mem G) : Prop :=
  ∃ (rq : Request G) (y : Party G → Pair) (w : Vec 6 Fq) (ct : Bytes) (c : Challenge), (∀ i ∈ M, y i ∈ Set.range G.draw) ∧
    w = dec (∑ i ∈ M, enc G.b (image pk.A (y i))) ∧ rq.rest.1 = take 64 (H (take 64 (H pk.encode) ++ msg)) ∧
    ct = take 48 (H (rq.rest.1 ++ w1Encode (G.steer pk.A w))) ∧ c = sampleInBall (H ct) ∧ f.msg = msg ∧
    complete s msg = {rq} ∧ Premise s ∧ (∀ i ∈ S, .answered i rq (G.load c) ∈ s.log) ∧ (f.n = 1 ↔ G.Peak c) ∧
    (∀ j, f.sig j = combine pk ct c w (modp (G := G) (scale c s₁ + ∑ i ∈ M, (y i).1))) ∧
    ∀ i, (s.disk i).head? = some ⟨if i ∈ M then fun j => 2 ^ 16 * (G.load c j ⌈/⌉ 2 ^ 16) else 0, ∅⟩
theorem complete_eq {s : Mem G} {k K b rq msg} (inv : Inv K (· = b) (· = rq) s k) (e : b.rid = rq.rid) (ne : (b.S \ G.C).Nonempty)
    (h : ∀ i ∈ b.S, .bound i b msg rq ∈ s.log) : complete s msg = {rq} ∧ Premise s := by
  refine ⟨Set.eq_singleton_iff_unique_mem.2 ⟨⟨b, e, ne, fun i m => h i (mem_sdiff.1 m).1⟩, fun x ⟨_, _, ⟨i, m⟩, h⟩ => inv.2 _ (h i m)⟩,
    .inl ⟨[b], fun x ⟨⟨i, m⟩, h⟩ => ?_, List.isChain_singleton _⟩⟩
  obtain ⟨sv, o, h⟩ := h i m
  exact List.mem_singleton.2 (inv.2 _ h)
theorem load_le (c : Challenge) (j : Fin 128) : 2 ^ 16 * (G.load c j ⌈/⌉ 2 ^ 16) ≤ G.P * 2 ^ 32 * 1 := by
  have : G.load c j ≤ G.P * 2 ^ 32 := by
    rw [Setting.load]; split_ifs with h
    exacts [h j, Nat.zero_le _]
  have : G.load c j ⌈/⌉ 2 ^ 16 ≤ G.P * 2 ^ 16 := (ceilDiv_le_iff_le_smul (by norm_num)).2 (by rw [smul_eq_mul]; omega)
  omega
/-- The sum of bodies less the pads is the sum of rounded images. -/
theorem sum_made {k : Secrets G} {b : Batch G} (sub : b.S ⊆ b.M) {y : Party G → Pair} {out : Party G → Dig × Pad G.b × Share G}
    {tok : Party G → Label G → Share G × Seed} (h : ∀ i ∈ b.M, Made g k b i (y i) (out i) (tok i)) :
    ∑ i ∈ b.M, (out i).2.1 - ∑ i ∈ b.S, (g (.com (b.rid, 0, i) (tok i (b.rid, 0, i)).2)).2 = ∑ i ∈ b.M, enc G.b (image k.A (y i)) := by
  rw [← sum_sdiff sub, ← sum_sdiff sub, add_sub_assoc, ← sum_sub_distrib]
  refine congrArg₂ _ (sum_congr rfl fun i m => ?_) (sum_congr rfl fun i m => ?_)
  · have := (h i (mem_sdiff.1 m).1).2
    rw [if_neg (mem_sdiff.1 m).2] at this
    rw [this]
  · have := (h i (sub m)).2
    rw [if_pos m] at this
    obtain ⟨sd, a, b⟩ := this
    rw [a, b, add_sub_cancel_right]
theorem At.imp {i v sv} {P P' : Proc G → Prop} (h : At i v sv P) (f : ∀ a, v.proc = some a → P a → P' a) : At i v sv P' := by
  obtain ⟨a, h₁, h₂, h₃, h₄, h₅⟩ := h
  exact ⟨a, h₁, h₂, h₃, h₄, f a h₁ h₅⟩

theorem run_honest (ok : Ready G M S) (I : Input G) (k₀ : Secrets G) (hA : k₀.A = I.a.2) (s₁ a) (hF : k₀.share = shares (modp s₁) a) (msg) :
    Runs g (take 64 (hashAt g (PK.of I.a I.t).encode)) (honest M S msg I) .start k₀ fun f s _ =>
      Ends (hashAt g) (.of I.a I.t) s₁ M S msg f s := by
  obtain ⟨⟨hp, hf, -, -⟩, -, hS, sub, dis⟩ := id ok
  generalize etr : take 64 (hashAt g (PK.of I.a I.t).encode) = tr
  unfold honest
  -- Start and Hello
  refine Runs.bind (runs_round M _ (Inv (Same k₀) (fun _ => False) fun _ => False) (fun i _ v _ => At i v [.empty] fun _ => True)
    (fun _ _ _ _ _ _ h => h) ⟨⟨rfl, rfl, rfl⟩, by simp [Book.State.start]⟩ fun i m s k iv e =>
      run_start iv (disjoint_left.1 dis m) (congrArg View.disk e)) fun _ s1 k1 ⟨i1, _, f1, p1⟩ => ?_
  refine Runs.bind (runs_round M _ _ (fun i _ v _ => At i v [.empty] (·.nonce ≠ none)) (fun _ _ _ _ _ _ h => h) i1
    fun i m s k iv e => run_hello iv (e ▸ p1 i m)) fun _ s2 k2 ⟨i2, _, f2, p2⟩ => runs_peek ?_
  dsimp only
  generalize en : (fun i : Party G => ((s2.procs i).bind (·.nonce)).getD 0) = n
  replace p2 (i) (m : i ∈ M) : At i (view s2 k2 i) [.empty] (·.nonce = some (n i)) := (p2 i m).imp fun a (ha : s2.procs i = _) h => by
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 h
    simp [← en, ha, hx]
  -- Deal
  refine runs_ask _ ?_
  obtain ⟨b, e⟩ : ∃ b : Batch G, b = ⟨⟨M, S, 1, n, .empty⟩, g (.order ⟨M, S, 1, n, .empty⟩)⟩ := ⟨_, rfl⟩
  have er : g (.order ⟨M, S, 1, n, .empty⟩) = b.rid := by rw [e]
  have ⟨eM, eS, eK⟩ : b.M = M ∧ b.S = S ∧ b.K = 1 := by simp [e]
  have et : (⟨b.rid, S, 1⟩ : Book.Triple G.N Dig) = b.triple := by rw [Book.Batch.triple, eS, eK]
  rw [er, et]
  refine Runs.bind (runs_round M _ (Inv (Same k₀) (· = b) fun _ => False) (fun i r v l =>
      At i v [⟨0, insert b.triple ∅⟩, .empty] (Has b false (if i ∈ S then some ⟨(r.place 0).1, none⟩ else none) 0) ∧
      (∃ sv o, .dealt i b sv o ∈ l) ∧ (∀ j ∈ M.erase i, cellAt g k₀.key (.word (.dealt b.rid i j)) = r.tag j) ∧
      ∃ y, Made g k₀ b i y (r.place 0) v.tok)
    (fun _ _ _ _ _ h ⟨a, ⟨sv, o, b⟩, c⟩ => ⟨a, ⟨sv, o, h b⟩, c⟩) (i2.mono i2.1 (fun _ => False.elim) fun _ => id)
    fun i m s k iv v => run_deal iv e (v ▸ p2 i m) ok m rfl) fun d s3 k3 ⟨i3, _, f3, p3⟩ => ?_
  choose! y hy using fun i m => (p3 i m).2.2.2
  obtain ⟨eA, eF, ek⟩ := i3.1
  -- Admit and Reveal
  refine Runs.bind (runs_round S _ (Inv (· = k3) (· = b) fun _ => False) (fun i _ v _ =>
      At i v [⟨0, insert b.triple ∅⟩, .empty] (Has b true (some ⟨((d i).place 0).1, none⟩) 0))
    (fun _ _ _ _ _ _ h => h) (i3.mono rfl (fun _ => id) fun _ => id) fun i m s k iv v =>
      run_admit iv (by have := (p3 i (sub m)).1; rwa [if_pos m, ← v] at this) fun j hj => ?_) fun _ s4 k4 ⟨i4, _, f4, p4⟩ => ?_
  · rw [eM, mem_erase] at hj
    rw [show k = k3 from iv.1, ek]
    exact (p3 j hj.2).2.2.1 i (mem_erase.2 ⟨hj.1.symm, sub m⟩)
  obtain rfl : k3 = k4 := i4.1.symm
  obtain ⟨rq, eq⟩ : ∃ rq : Request G, rq = ⟨b.rid, 0, fun j => ((d j).place 0).1, take 64 (hashAt g (tr ++ msg)),
    ∑ j ∈ M, ((d j).place 0).2.1⟩ := ⟨_, rfl⟩
  refine Runs.bind (runs_round S _ (Inv (· = k3) (· = b) (· = rq)) (fun i r v l =>
      At i v [⟨0, insert b.triple ∅⟩, .empty] (Has b true (some ⟨((d i).place 0).1, some rq⟩) 0) ∧ .bound i b msg rq ∈ l ∧
      r.opening = (k3.token (i, b.rid, 0, i)).2)
    (fun _ _ _ _ _ h ⟨a, b, c⟩ => ⟨a, h b, c⟩) (i4.mono rfl (fun _ => id) fun _ => False.elim) fun i m s k iv v => by
      obtain rfl : k3 = k := iv.1.symm
      exact run_reveal iv (L := fun j => ((d j).place 0).1) (v ▸ p4 i m) eq rfl) fun o s5 k5 ⟨i5, _, f5, p5⟩ => ?_
  obtain rfl : k3 = k5 := i5.1.symm
  -- The challenge
  have ew : ∑ j ∈ M, ((d j).place 0).2.1 - ∑ j ∈ S, (g (.com (b.rid, 0, j) (o j).opening)).2 = ∑ i ∈ M, enc G.b (image I.a.2 (y i)) := by
    rw [← hA, ← eM, ← sum_made (eS ▸ eM ▸ sub) fun i m => hy i (eM ▸ m), eS]
    exact congrArg _ (sum_congr rfl fun j m => by rw [(p5 j m).2.2]; rfl)
  obtain ⟨w, hw⟩ : ∃ w, w = dec (∑ i ∈ M, enc G.b (image I.a.2 (y i))) := ⟨_, rfl⟩
  obtain ⟨ct, hct⟩ : ∃ ct, ct = take 48 (hashAt g (rq.rest.1 ++ w1Encode (G.steer I.a.2 w))) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = sampleInBall (hashAt g ct) := ⟨_, rfl⟩
  have tok (i) (m : i ∈ S) : (k3.token (i, b.rid, 0, i)).1 = modp (y i).1 ∧ (g (.com (b.rid, 0, i) (o i).opening)).1 = ((d i).place 0).1 := by
    have := (hy i (sub m)).2
    rw [if_pos (eS ▸ m)] at this
    obtain ⟨sd, (h₁ : k3.token _ = _), h₂⟩ := this
    rw [(p5 i m).2.2, h₁, h₂]; exact ⟨rfl, rfl⟩
  have ec : challengeAt k3.A (fun y => g (.h y)) (fun x o => g (.com x o)) S rq (fun j => (o j).opening) = some (ct, c) := by
    rw [challengeAt, if_pos fun j m => by rw [eq]; exact (tok j m).2, hc, hct, hw, ← ew, eA, hA, eq]; rfl
  -- Answer, Close and Settle
  obtain ⟨u, hu⟩ : ∃ u : Party G → Share G, u = fun i => modp (y i).1 + scale c (lagrange S i • shares (modp s₁) a i) +
    (∑ j ∈ M \ S, cellAt g k₀.key (.hand (b.rid, 0, j) i) + signed S i fun j => cellAt g k₀.key (.mask rq ct (min i j) (max i j))) := ⟨_, rfl⟩
  refine Runs.bind (runs_round S _ _ (fun i r v l => At i v [⟨0, insert b.triple ∅⟩, .empty] (Has b true none (0 + G.load c)) ∧
      .answered i rq (G.load c) ∈ l ∧ r.response = if G.Peak c then some (if G.Peak c then u i else 0) else none)
    (fun _ _ _ _ _ h ⟨a, b, c⟩ => ⟨a, h b, c⟩) i5 fun i m s k iv v => by
      obtain rfl : k3 = k := iv.1.symm
      refine run_answer iv (v ▸ (p5 i m).1) ?_
      have : rq.rid = b.rid ∧ rq.k = 0 := by simp [eq]
      simp only [answerAt, shape, eM, eS, ec, Option.map_some, this, (tok i m).1, eF, hF, ek, hu]
      rw [this.1, this.2]) fun z s6 k6 ⟨i6, l6, f6, p6⟩ => runs_peek ?_
  obtain rfl : k3 = k6 := i6.1.symm
  generalize en : (fun j : Party G => ((s6.procs j).bind (·.held b.rid)).elim 0 (·.closing G.board Book.all)) = rep
  have hrep (j) (m : j ∈ S) : rep j = fun n => G.load c n ⌈/⌉ 2 ^ 16 := by
    obtain ⟨a, (ha : s6.procs j = _), -, -, -, h, hh, hb, -, ht, hr⟩ := (p6 j m).1
    simp only [← en, ha, hh, Option.bind_some, Option.elim, closing_eq (hb ▸ eK) ht, hr, zero_add]
  refine Runs.bind (runs_round S _ _ (fun i r v _ => At i v [⟨0, insert b.triple ∅⟩, .empty] (fun _ => True) ∧
      ∀ j, cellAt g k3.key (.word (.report b.rid i j fun n => (0 + G.load c) n ⌈/⌉ 2 ^ 16)) = r.tag j)
    (fun _ _ _ _ _ _ h => h) i6 fun i m s k iv v => by
      obtain rfl : k3 = k := iv.1.symm
      exact run_close iv (v ▸ (p6 i m).1) eK (eS ▸ m)) fun t s7 k7 ⟨i7, l7, f7, p7⟩ => ?_
  obtain rfl : k3 = k7 := i7.1.symm
  have p7' (i) (m : i ∈ M) : At i (view s7 k3 i) [⟨0, insert b.triple ∅⟩, .empty] fun _ => True := by
    by_cases h : i ∈ S
    · exact (p7 i h).1
    · rw [f7 i h, f6 i h, f5 i h, f4 i h]; exact (p3 i m).1.imp fun _ _ _ => trivial
  refine Runs.bind (runs_round M _ _ (fun i _ v _ => v.disk.head? =
      some ⟨fun n => min (2 ^ 16 * b.triple.S.sup (rep · n)) (G.P * 2 ^ 32 * b.triple.K), ∅⟩)
    (fun _ _ _ _ _ _ h => h) i7 fun i m s k iv v => by
      obtain rfl : k3 = k := iv.1.symm
      rw [← eS]
      refine run_settle iv (v ▸ p7' i m) ((hf.trans_le hS).trans_eq (congrArg card eS.symm)) fun j hj => ?_
      rw [hrep j (eS ▸ hj), ← (p7 j (eS ▸ hj)).2 i, zero_add]; rfl) fun _ s8 k8 ⟨i8, l8, f8, p8⟩ => ?_
  -- Combine
  refine runs_bind (runs_asks _ (fun j => if j ∈ S then g (.com (b.rid, 0, j) (o j).opening) else 0) (fun j P h => ?_) ?_)
  · split_ifs at h ⊢
    exacts [runs_call (((det_ask _).map (·, s8)).vault h), runs_pure h]
  refine runs_bind (runs_ask _ (runs_ask _ (runs_pure (runs_bind (runs_ask _ (runs_ask _ (runs_pure (runs_pure ?_))))))))
  have ne : S.Nonempty := card_pos.1 (by omega)
  have em : take 64 (g (.h (take 64 (g (.h (PK.of I.a I.t).encode)) ++ msg))) = rq.rest.1 := by rw [eq, ← etr]
  have es : ∑ j ∈ S, (if j ∈ S then g (.com (b.rid, 0, j) (o j).opening) else 0).2 = ∑ j ∈ S, (g (.com (b.rid, 0, j) (o j).opening)).2 :=
    sum_congr rfl fun j m => by rw [if_pos m]
  rw [es, ew, ← hw, em, ← hct, ← hc]
  have ⟨c₁, c₂⟩ := complete_eq (msg := msg) i8 (by rw [eq]) (eS ▸ ne.mono (subset_sdiff.2 ⟨subset_rfl, dis.mono_left sub⟩))
    fun i m => l8 (l7 (l6 (p5 i (eS ▸ m)).2.1))
  have peak : (∀ i ∈ S, (z i).response ≠ none) ↔ G.Peak c :=
    ⟨fun h => by obtain ⟨i, m⟩ := ne; by_contra n; exact h i m (by rw [(p6 i m).2.2, if_neg n]), fun h i m => by simp [(p6 i m).2.2, h]⟩
  have disks (i) : (s8.disk i).head? = some ⟨if i ∈ M then fun j => 2 ^ 16 * (G.load c j ⌈/⌉ 2 ^ 16) else 0, ∅⟩ := by
    split_ifs with m
    · refine (p8 i m).trans (congrArg (fun U => some (⟨U, ∅⟩ : Book.Ledger ..)) (funext fun j => ?_))
      rw [← et, sup_congr rfl fun x hx => by rw [hrep x hx], sup_const ne]
      exact min_eq_left (load_le c j)
    · have n : i ∉ S := fun h => m (sub h)
      have := congrArg View.disk ((f8 i m).trans ((f7 i n).trans ((f6 i n).trans ((f5 i n).trans ((f4 i n).trans ((f3 i m).trans
        ((f2 i m).trans (f1 i m))))))))
      exact congrArg List.head? this
  split_ifs with h
  · refine ⟨rq, y, w, ct, c, fun i m => (hy i m).1, hw, em.symm, hct, hc, rfl, c₁, c₂, fun i m => l8 (l7 (p6 i m).2.1),
      iff_of_true rfl (peak.1 h), fun _ => congrArg (combine (.of I.a I.t) ct c w) ?_, disks⟩
    rw [← sum_parts hp (by omega) s₁ a hS sub c (fun i => (y i).1) (fun j i => cellAt g k₀.key (.hand (b.rid, 0, j) i))
      fun lo hi => cellAt g k₀.key (.mask rq ct lo hi)]
    refine congrArg₂ _ (sum_congr rfl fun i m => by simp only [(p6 i m).2.2, if_pos (peak.1 h), Option.getD_some, hu])
      (sum_congr rfl fun j m => ?_)
    have := (hy j (mem_sdiff.1 m).1).2
    rw [eS, if_neg (mem_sdiff.1 m).2] at this
    rw [this]
  · exact ⟨rq, y, w, ct, c, fun i m => (hy i m).1, hw, em.symm, hct, hc, rfl, c₁, c₂, fun i m => l8 (l7 (p6 i m).2.1),
      iff_of_false zero_ne_one (mt peak.2 h), fun j => j.elim0, disks⟩
end HelpedWhiteout.Wit
