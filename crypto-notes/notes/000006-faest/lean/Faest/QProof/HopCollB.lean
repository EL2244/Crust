import Faest.QProof.HopCollA
import Faest.Proof.SoundStep
/-! Logs of the real game, and the collision predicate. -/
namespace Faest
open Prog hiding pure bind
open HC
namespace Ctx
variable {C : Ctx}

def Ent (C : Ctx) (c : Cache C.P.M) (mu : C.Mu) (ch1 : C.Ch1) (ch2 : C.Ch2) : Prop :=
  (∃ com cc cm p a, ((⟨.H21, C.z1 mu com cc cm p⟩ : Query), a) ∈ c ∧ a.setWidth _ = ch1) ∧
  (∃ ut vt d a, ((⟨.H22, C.z2 ch1 ut vt d⟩ : Query), a) ∈ c ∧ a.setWidth _ = ch2)

def Ent0 (C : Ctx) (pk : PK C.P) (c : Cache C.P.M) (r : Bits × C.Mu × C.Ch1 × C.Ch2) : Prop :=
  (∃ a, ((⟨.H20, C.z0 pk r.1⟩ : Query), a) ∈ c ∧ a.setWidth _ = r.2.1) ∧ C.Ent c r.2.1 r.2.2.1 r.2.2.2

theorem Ent0.mono {pk c c' r} (h : C.Ent0 pk c r) (s : c ⊆ c') : C.Ent0 pk c' r :=
  let ⟨⟨a, x, y⟩, ⟨_, _, _, _, a1, x1, y1⟩, ⟨_, _, _, a2, x2, y2⟩⟩ := h
  ⟨⟨a, s x, y⟩, ⟨_, _, _, _, a1, s x1, y1⟩, ⟨_, _, _, a2, s x2, y2⟩⟩

theorem al_hash {H : Fn C.P.M} {β : Type} {t inp n} {g : BitVec n → Prog C.O β} {c Q}
    (h : AL H (g ((H ⟨t, inp⟩).setWidth n)) ((⟨t, inp⟩, H ⟨t, inp⟩) :: c) Q) :
    AL H ((C.hash t inp n).bind g) c Q := h

theorem al_signRest (H : Fn C.P.M) (k pk mu t c) :
    AL H (C.signRest k pk mu t) c fun r c' => C.Ent c' mu r.2.1 r.2.2 := by
  unfold signRest
  simp only [bind_eq, pure_eq]
  refine AL.skip _ fun _ _ _ => AL.skip _ fun _ _ _ => AL.skip _ fun _ _ _ => AL.skip _ fun _ _ _ =>
    al_hash (al_hash (AL.skip _ fun r c' s => ?_))
  split <;> exact ⟨⟨_, _, _, _, _, s (List.mem_cons_of_mem _ List.mem_cons_self), rfl⟩,
    ⟨_, _, _, _, s List.mem_cons_self, rfl⟩⟩

theorem al_chals (H : Fn C.P.M) (pk msg σ c) :
    AL H (C.chals pk msg σ) c fun x c' => C.Ent0 pk c' (msg, x) := by
  unfold chals
  simp only [bind_eq, pure_eq]
  refine al_hash (AL.skip _ fun _ _ s1 => AL.skip _ fun _ _ s2 => AL.skip _ fun _ _ s3 =>
    al_hash (al_hash ?_))
  exact ⟨⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (s3 (s2 (s1 List.mem_cons_self)))), rfl⟩,
    ⟨_, _, _, _, _, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩,
    ⟨_, _, _, _, List.mem_cons_self, rfl⟩⟩

def hcProj (r : Bits × C.Mu × C.Ch1 × C.Ch2 × Option Bits) : Bits × C.Mu × C.Ch1 × C.Ch2 :=
  (r.1, r.2.1, r.2.2.1, r.2.2.2.1)

def LInv (C : Ctx) (pk : PK C.P) (c : Cache C.P.M) (s : C.Log) : Prop := ∀ r ∈ s, C.Ent0 pk c (hcProj r)

def freshIn (C : Ctx) (s : C.Log) (x : C.Mu × C.Ch1 × C.Ch2) : Bool :=
  (s.map (·.2)).all fun r => r.1 != x.1 && r.2.1 != x.2.1 && r.2.2.1 != x.2.2

theorem LInv.mono {pk c c'} {s : C.Log} (h : C.LInv pk c s) (e : c ⊆ c') : C.LInv pk c' s :=
  fun r hr => (h r hr).mono e

theorem al_logOracles (H : Fn C.P.M) (getT k pk x s c) (h : C.LInv pk c s) :
    AL H (C.logOracles getT k pk x s) c fun r c' => C.LInv pk c' r.2 := by
  cases x with
  | ro q => exact fun r hr => (h r hr).mono fun _ x => List.mem_cons_of_mem _ x
  | sign msg =>
    refine al_hash (AL.skip _ fun t c1 s1 => AL.bind ((al_signRest H k pk _ t c1).mono_ext
      fun r c2 s2 e y hy => ?_))
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨⟨_, s2 (s1 List.mem_cons_self), rfl⟩, e⟩
    · exact (h y hy).mono fun _ x => s2 (s1 (List.mem_cons_of_mem _ x))

theorem allLog_simulate {d α} (H : Fn C.P.M) (getT k pk) (p : QProg C.WSig C.P.M d α) {β}
    (g : α × C.Log → QProg C.O C.P.M d β) (Q) (hg : ∀ r c, C.LInv pk c r.2 → (g r).AllLog H c Q)
    (s c) (h : C.LInv pk c s) :
    ((p.simulate (C.logOracles getT k pk) (fun _ _ => none) s).bind g).AllLog H c Q := by
  induction p generalizing s c with
  | pure a => exact hg _ _ h
  | unif n k ih => exact fun i => ih i s c h
  | gate U _ k ih => exact ih s c h
  | measure b k ih => exact fun i => ih i s c h
  | qquery x put _ k ih => exact ih s c h
  | query x kk ih =>
    have key : ∀ (a : Prog C.O (C.WSig.R x × C.Log)) c, AL H a c (fun r c' => C.LInv pk c' r.2) →
        (((QProg.ofProg a).bind fun rs => (kk rs.1).simulate (C.logOracles getT k pk) (fun _ _ => none) rs.2).bind
          g).AllLog H c Q := by
      intro a
      induction a with
      | pure r => exact fun c hc => ih _ _ _ hc
      | unif n k' ih' => exact fun c hc i => ih' i c (hc i)
      | query q k' ih' => exact fun c hc => ih' _ _ hc
    exact key _ c (al_logOracles H getT k pk x s c h)

def CollP (C : Ctx) (c : Cache C.P.M) : Prop :=
  ¬ NoColl .H20 (2 * C.P.lam) c ∨ ¬ NoColl .H21 (8 * C.P.lam + 64) c ∨ ¬ NoColl .H22 (3 * C.P.lam + 64) c

theorem coll_mu {pk c r r'} (h : C.Ent0 pk c r) (h' : C.Ent0 pk c r') (hne : r.1 ≠ r'.1)
    (e : r.2.1 = r'.2.1) : C.CollP c := by
  obtain ⟨⟨a, x, y⟩, _⟩ := h
  obtain ⟨⟨a', x', y'⟩, _⟩ := h'
  exact Or.inl fun n => hne (z0_inj (congrArg Query.inp (n _ x _ x' rfl rfl (by simp only [y, y', e])))).2

theorem coll_of {pk c r r'} (h : C.Ent0 pk c r) (h' : C.Ent0 pk c r') (hne : r.1 ≠ r'.1)
    (e : ¬ (r.2.1 ≠ r'.2.1 ∧ r.2.2.1 ≠ r'.2.2.1 ∧ r.2.2.2 ≠ r'.2.2.2)) : C.CollP c := by
  by_cases e0 : r.2.1 = r'.2.1
  · exact coll_mu h h' hne e0
  obtain ⟨_, ⟨_, _, _, _, a1, x1, y1⟩, ⟨_, _, _, a2, x2, y2⟩⟩ := h
  obtain ⟨_, ⟨_, _, _, _, a1', x1', y1'⟩, ⟨_, _, _, a2', x2', y2'⟩⟩ := h'
  by_cases e1 : r.2.2.1 = r'.2.2.1
  · exact Or.inr (Or.inl fun n => e0 (z1_inj (congrArg Query.inp
      (n _ x1 _ x1' rfl rfl (by simp only [y1, y1', e1])))).1)
  have e2 : r.2.2.2 = r'.2.2.2 := Classical.byContradiction fun e2 => e ⟨e0, e1, e2⟩
  exact Or.inr (Or.inr fun n => e1 (z2_inj (congrArg Query.inp
      (n _ x2 _ x2' rfl rfl (by simp only [y2, y2', e2])))).1)

theorem coll_clash {pk c} {s : C.Log} (h : C.LInv pk c s) (hb : C.noClash s = false) : C.CollP c := by
  simp only [noClash, List.all_eq_false, List.all_eq_true, Classical.not_forall] at hb
  obtain ⟨r, hr, r', hr', hb⟩ := hb
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, not_or, Classical.not_not] at hb
  exact coll_mu (h r hr) (h r' hr') hb.1 hb.2

theorem coll_leaf {pk c} {s : C.Log} {msg x} (h : C.LInv pk c s) (hx : C.Ent0 pk c (msg, x))
    (hm : (s.map (·.1)).contains msg = false) (hb : (C.freshIn s x && C.noClash s) = false) : C.CollP c := by
  rw [Bool.and_eq_false_iff] at hb
  rcases hb with hb | hb
  · simp only [freshIn, List.all_map, List.all_eq_false] at hb
    obtain ⟨r, hr, hb⟩ := hb
    refine coll_of (h r hr) hx (fun e => ?_) fun e => hb (by
      simp only [hcProj] at e; simp [e.1, e.2.1, e.2.2])
    have : msg ∈ s.map (·.1) := List.mem_map.2 ⟨r, hr, e⟩
    simp [this] at hm
  · exact coll_clash h hb

def collLen (C : Ctx) : Tag → Nat
  | .H20 => 2 * C.P.lam
  | .H21 => 8 * C.P.lam + 64
  | _ => 3 * C.P.lam + 64

theorem noColl_mono {m t n} {c c' : Cache m} (s : ∀ e ∈ c, e.1.tag = t → e ∈ c') (h : NoColl t n c') :
    NoColl t n c := fun e he e' he' a b => h e (s e he a) e' (s e' he' b) a b

theorem hc_noColl_cons {m t n} {c : Cache m} {x a} (h : NoColl t n c) (h' : ¬ NoColl t n ((x, a) :: c)) :
    x.tag = t ∧ HitAns t n a c := by
  refine Classical.byContradiction fun k => h' fun e he e' he' t1 t2 w => ?_
  rcases List.mem_cons.1 he with rfl | he <;> rcases List.mem_cons.1 he' with rfl | he'
  · rfl
  · exact absurd ⟨t1, e', he', t2, w.symm⟩ k
  · exact absurd ⟨t2, e, he, t1, w⟩ k
  · exact h e he e' he' t1 t2 w

theorem collP_mono {c c' : Cache C.P.M} (s : ∀ e ∈ c, e.1.tag ∈ [Tag.H20, .H21, .H22] → e ∈ c')
    (h : C.CollP c) : C.CollP c' := by
  rcases h with h | h | h
  · exact Or.inl fun k => h (noColl_mono (fun e he t => s e he (by simp [t])) k)
  · exact Or.inr (Or.inl fun k => h (noColl_mono (fun e he t => s e he (by simp [t])) k))
  · exact Or.inr (Or.inr fun k => h (noColl_mono (fun e he t => s e he (by simp [t])) k))

theorem noColl_nil {m t n} : NoColl (m := m) t n [] := fun _ he => absurd he List.not_mem_nil

theorem collP_hit {c : Cache C.P.M} {x a} (hp : ¬ C.CollP c) (h : C.CollP ((x, a) :: c)) :
    HitAns x.tag (C.collLen x.tag) a c := by
  simp only [CollP, not_or, Classical.not_not] at hp
  rcases h with h | h | h
  · obtain ⟨e, k⟩ := hc_noColl_cons hp.1 h; rw [e]; exact k
  · obtain ⟨e, k⟩ := hc_noColl_cons hp.2.1 h; rw [e]; exact k
  · obtain ⟨e, k⟩ := hc_noColl_cons hp.2.2 h; rw [e]; exact k

theorem collP_step {c : Cache C.P.M} {x : Query} {n : Nat} (hl : c.length ≤ n) (hp : ¬ C.CollP c) :
    avg (fun a => ind (C.CollP ((x, a) :: c))) ≤ (n : Rat) / 2 ^ C.collLen x.tag := by
  have hM : C.collLen x.tag ≤ C.P.M := by unfold collLen Params.M; split <;> omega
  have h1 : avg (fun a => ind (C.CollP ((x, a) :: c))) ≤
      avg (fun a : C.Ans => ind (HitAns x.tag (C.collLen x.tag) a c)) :=
    avg_mono fun a => ind_mono (collP_hit hp)
  have h2 := hitAns_bound hM x.tag c
  have h3 : count x.tag c ≤ n := Nat.le_trans List.countP_le_length hl
  exact Rat.le_trans h1 (Rat.le_trans h2 (div_le_div_right' (Rat.pow_nonneg (by decide))
    (Rat.natCast_le_natCast.2 h3)))

theorem recP_coll (n : Nat) : RecP [.H20, .H21, .H22] (fun _ c => C.CollP c) n
    (fun t => (n : Rat) / 2 ^ C.collLen t) :=
  ⟨fun _ _ _ _ h => h, fun _ _ _ s h => collP_mono s h,
    fun _ h => h.elim (· noColl_nil) fun h => h.elim (· noColl_nil) (· noColl_nil),
    fun _ _ _ _ _ _ hl _ hp => collP_step hl hp⟩

end Ctx
end Faest
