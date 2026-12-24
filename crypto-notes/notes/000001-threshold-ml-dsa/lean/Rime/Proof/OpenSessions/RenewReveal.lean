import Rime.Proof.OpenSessions.RenewCommit
open Common.Hop
noncomputable section
namespace Rime.Sess.Renew
open Classical Function Shared.Games Shared.GamesRime Common Rime.Open
open scoped ENNReal
variable {ℓ : Line} {W : World ℓ.n} {Z α β : Type} {V : Z → Type} {C' : PieceSet (setting ℓ W)} {x : Req ℓ W}

def afterT (C' : PieceSet (setting ℓ W)) (g : (z : Z) → V z) (m : Sim ℓ W V) (grp : Group (setting ℓ W))
    (a : Share (setting ℓ W)) (room : Room) (x : Req ℓ W) (K : Kept ℓ W)
    (Ψ : Gave x → Other ℓ W → ℝ≥0∞) (t : Other ℓ W) : ℝ≥0∞ := after C' g m grp a room x K (fun y s => Ψ y s.other) ⟨none, t⟩
abbrev OrderT (C' : PieceSet (setting ℓ W)) (A : Mat) (i : Parties ℓ) (Ψ Ψ' : Gave x → Other ℓ W → ℝ≥0∞) : Prop :=
  ∀ y t t', Like C' i ⟨none, t⟩ ⟨none, t'⟩ → mean (tokLaw C' A i t) (Ψ y) ≤ Ψ' y t'
theorem keeps_of (carry : ∀ (Z : Type) (V : Z → Type) (g : (z : Z) → V z) m grp a room K Φ o t,
      after C' g m grp a room x K Φ ⟨o, t⟩ = afterT C' g m grp a room x K (fun y t => Φ y ⟨o, t⟩) t)
    (tok : ∀ (Z : Type) (V : Z → Type) (g : (z : Z) → V z) b f grp a room K t t' Ψ Ψ', Like C' a.i ⟨none, t⟩ ⟨none, t'⟩ →
      OrderT C' grp.A a.i Ψ Ψ' → mean (tokLaw C' grp.A a.i t) (afterT C' g (written b f) grp a room x K Ψ) ≤
        afterT C' g (renewed b f) grp a room x K Ψ' t') : Keeps C' x := by
  intro Z V g b f grp a room K ⟨o, t⟩ ⟨o', t'⟩ Φ Φ' h H
  obtain rfl : o = o' := h.1
  have e (m : Sim ℓ W V) (Φ : Gave x → Link ℓ W → ℝ≥0∞) t : (mean (offerLaw o) fun o => after C' g m grp a room x K Φ ⟨o, t⟩) =
      afterT C' g m grp a room x K (fun y t => mean (offerLaw o) fun o => Φ y ⟨o, t⟩) t := by
    simp only [carry]; exact mean_comm ..
  simp only [mean_linkLaw, if_true, Bool.false_eq_true, if_false, mean_pure]
  rw [mean_comm]; simp only [e]
  refine tok Z V g b f grp a room K t t' _ _ ⟨rfl, h.2⟩ fun y u u' hu => ?_
  have := H y ⟨o, u⟩ ⟨o, u'⟩ ⟨rfl, hu.2⟩
  simp only [mean_linkLaw, if_true, Bool.false_eq_true, if_false, mean_pure] at this
  exact (mean_comm ..).trans_le this
def shape (t : Other ℓ W) : Option (Dig × Option (Cont ℓ)) := t.map fun p => (p.1.o.u, p.2)
theorem shape_law {A i} (t : Other ℓ W) : ∀ u ∈ (tokLaw C' A i t).support, shape u = shape t := by
  intro u hu
  rcases t with _ | ⟨k, _ | c⟩
  · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hu; rfl
  all_goals dsimp only [tokLaw] at hu; split at hu
  · obtain ⟨p, -, hu⟩ := (PMF.mem_support_bind_iff _ _ _).1 hu
    obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu; rfl
  · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hu; rfl
  · obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu; rfl
  · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hu; rfl
theorem shape_like {i} {t t' : Other ℓ W} (h : Like C' i ⟨none, t⟩ ⟨none, t'⟩) : shape t = shape t' := by
  rcases h.2 with e | ⟨k, c, p, z, -, e, e'⟩
  · exact congrArg shape e
  · cases e; cases e'; rfl
theorem gone {A i} {Ψ Ψ' : Gave x → Other ℓ W → ℝ≥0∞} (H : OrderT C' A i Ψ Ψ') (y) : Ψ y none ≤ Ψ' y none := by
  simpa only [tokLaw, mean_pure] using H y none none (like_refl ..)
theorem gone' {A i} {Ψ Ψ' : Gave x → Other ℓ W → ℝ≥0∞} (H : OrderT C' A i Ψ Ψ') (μ : PMF β) (y) :
    mean μ (fun _ => Ψ y none) ≤ Ψ' y none := (mean_const ..).trans_le (gone H y)

variable (C') (g : (z : Z) → V z) (m : Sim ℓ W V) (grp : Group (setting ℓ W)) (a : Share (setting ℓ W)) (room : Room) (K : Kept ℓ W)
variable {u : Dig} {pick : Key} {cms : Parties ℓ → Dig} {sealed : Fin ℓ.K → Wrap ℓ.t} {ctx msg : Bytes}
def showing (Ψ : Gave (.reveal u pick cms sealed ctx msg : Req ℓ W) → Other ℓ W → ℝ≥0∞) (c : Cont ℓ) (sig : W.identity.Sig) (k : Tok ℓ W) : ℝ≥0∞ :=
  ev g (shows m C' grp a k pick) K fun r => Ψ (some (r.1.1, r.1.2, sig), [.bind k.S c.ct (format ctx msg)], false, r.2) (some (k, some c))
def revealing (Ψ : Gave (.reveal u pick cms sealed ctx msg : Req ℓ W) → Other ℓ W → ℝ≥0∞) (k : Tok ℓ W) : ℝ≥0∞ :=
  if cms a.i = k.cm then ev g (muOf m.f grp.pk (format ctx msg)) K fun r =>
    ev g (look m (.ct grp.gid r.1.bytes k.S pick (cms ·) sealed)) r.2 fun y => if room.bind y.1 then
      mean (fixed g (m.sign a.i a.ks (signed grp.gid (_root_.Rime.number a.i) y.1) k.rnd)) fun s => s.elim (Ψ (none, [], false, y.2) none) fun sig =>
        ev g (if Hidden C' a.i k.S then m.renew grp a.i k ⟨r.1, pick, y.1, cms, sealed⟩ else pure (some k)) y.2 fun w =>
          w.1.elim (Ψ (none, [], true, w.2) none) (showing C' g m grp a w.2 Ψ ⟨r.1, pick, y.1, cms, sealed⟩ sig)
    else Ψ (none, [], false, y.2) none
  else Ψ (none, [], false, K) none
variable {C'}
theorem reveal_on (Φ o) {k : Tok ℓ W} (h : k.o.u = u ∧ ctx.length < 256) :
    after C' g m grp a room (.reveal u pick cms sealed ctx msg) K Φ ⟨o, some (k, none)⟩ =
      revealing C' g m grp a room K (fun y t => Φ y ⟨o, t⟩) k := by
  refine (ev_ite ..).trans ((if_pos h).trans ((ev_ite ..).trans (ite_congr rfl (fun _ => ?_) fun _ => ev_pure ..)))
  refine (ev_bind ..).trans (congrArg _ (funext fun r => (ev_bind ..).trans (congrArg _ (funext fun y => ?_))))
  refine (ev_ite ..).trans (ite_congr rfl (fun _ => ?_) fun _ => ev_pure ..)
  refine (ev_bind ..).trans ((ev_up ..).trans (congrArg _ (funext fun s => ?_)))
  rcases s with _ | sig
  · exact ev_pure ..
  by_cases hk : Hidden C' a.i k.S
  all_goals
    simp only [hk, if_true, if_false, Option.elim_some]
    refine (ev_bind ..).trans (congrArg _ (funext fun ⟨w, K⟩ => ?_))
    rcases w with _ | w
    · exact ev_pure ..
    · exact (ev_bind ..).trans (congrArg _ (funext fun _ => ev_pure ..))
theorem reveal_off (Φ o) {t : Other ℓ W} (h : ¬ (shape t = some (u, none) ∧ ctx.length < 256)) :
    after C' g m grp a room (.reveal u pick cms sealed ctx msg) K Φ ⟨o, t⟩ = Φ (none, [], false, K) ⟨o, t⟩ := by
  rcases t with _ | ⟨k, _ | c⟩
  · exact ev_pure ..
  · exact (ev_ite ..).trans ((if_neg fun e => h ⟨by rw [← e.1]; rfl, e.2⟩).trans (ev_pure ..))
  · exact ev_pure ..
theorem ite_le_ite' {c : Prop} {d : Decidable c} {x x' y y' : ℝ≥0∞} (h : x ≤ x') (h' : y ≤ y') : (if c then x else y) ≤ if c then x' else y' := by
  split <;> assumption
theorem mapM_congr {ι : Type} {l : List ι} {f f' : ι → M ℓ W V α} (h : ∀ j ∈ l, f j = f' j) : l.mapM f = l.mapM f' := by
  induction l with
  | nil => rfl
  | cons j l ih => rw [List.mapM_cons, List.mapM_cons, h j List.mem_cons_self, ih fun j hj => h j (List.mem_cons_of_mem _ hj)]
variable (b : (x : Pt ℓ W) → Prog Z V x.Ans) (f : Bytes → Prog Z V Out)
theorem showing_le {Ψ Ψ' : Gave (.reveal u pick cms sealed ctx msg : Req ℓ W) → Other ℓ W → ℝ≥0∞} (H : OrderT C' grp.A a.i Ψ Ψ')
    {k : Tok ℓ W} (hk : Hidden C' a.i k.S) (c : Cont ℓ) (hc : c.pick = pick) (sig : W.identity.Sig) :
    (mean (pairsLaw W (placeOf ℓ a.i k.S.1)) fun p => mean (lateLaw ℓ) fun z =>
      showing C' g (written b f) grp a K Ψ c sig (late (paired grp.A (placeOf ℓ a.i k.S.1) k p) z)) ≤
    ev g ((renewed b f).renew grp a.i k c) K fun w => w.1.elim (Ψ' (none, [], true, w.2) none)
      (showing C' g (renewed b f) grp a w.2 Ψ' c sig) := by
  subst hc
  set P := placeOf ℓ a.i k.S.1 with hP
  refine le_of_le_of_eq ?_ (ev_up ..).symm
  simp only [fixed_bind, fixed_sample, mean_bind, fixed_pure, mean_pure, Option.elim_some, nonceLaw, mean_each_map, ← hP]
  rw [pairsLaw, mean_splice _ (live ℓ.K c.pick)]
  refine mean_mono _ fun p _ => mean_mono _ fun y _ => ?_
  have e : atLive c.pick (fun i => (nonceOf (W := W) P (y i)).getD 0) (fun j => (nonceOf (W := W) P (p j)).getD 0) =
      fun j => (nonceOf (W := W) P (splice (live ℓ.K c.pick) y p j)).getD 0 :=
    splice_map (fun x => (nonceOf (W := W) P x).getD 0) (live ℓ.K c.pick) y p
  rw [e]
  generalize hq : splice (live ℓ.K c.pick) y p = q
  let k' : Tok ℓ W := { k with
    pair := p, x := fun j => (nonceOf (W := W) P (q j)).getD 0, hv := fun j => encodeHigh (image grp.A ((nonceOf (W := W) P (q j)).getD 0)) }
  have s : shows (written b f) C' grp a (paired grp.A P k q) c.pick = shows (renewed b f) C' grp a k' c.pick := by
    unfold shows
    simp only [show Hidden C' a.i (paired grp.A P k q).S from hk, show Hidden C' a.i k'.S from hk, if_true]
    refine congrArg _ (funext fun sd => congrArg (· >>= _) (mapM_congr fun j hj => ?_))
    have : q j = p j := hq ▸ splice_off ((mem_audited _ _ j).1 (by simpa using hj)) y p
    exact congrArg (fun x => (written b f).show (.ns grp.gid a.i j) (k.o.no + 2 * j) ((k.o.cell j).1.1, xorPair x (k.mask j))) this
  refine le_of_le_of_eq (mix_ev (p := shows (written b f) C' grp a (paired grp.A P k q) c.pick) fun r => ?_) (congrArg (ev g · K _) s)
  have := H (some (r.1.1, r.1.2, sig), [.bind k.S c.ct (format ctx msg)], false, r.2) (some (paired grp.A P k q, some c))
    (some (k', some c)) ⟨rfl, .inr ⟨k', c, q, fun j => (xorPair (q j) (k.mask j), (k.o.cell j).2.2), hk, rfl, by simp only [paired, k']⟩⟩
  simp only [tokLaw, show Hidden C' a.i (paired grp.A P k q).S from hk, if_true, mean_map] at this
  exact this
theorem keeps_reveal : Keeps C' (.reveal u pick cms sealed ctx msg : Req ℓ W) := by
  refine keeps_of (fun Z V g m grp a room K Φ o t => ?_) fun Z V g b f grp a room K t t' Ψ Ψ' h H => ?_
  · by_cases c : shape t = some (u, none) ∧ ctx.length < 256
    · rcases t with _ | ⟨k, _ | _⟩ <;> try cases c.1
      rw [afterT, reveal_on _ _ _ _ _ _ _ _ ⟨rfl, c.2⟩, reveal_on _ _ _ _ _ _ _ _ ⟨rfl, c.2⟩]
    · rw [afterT, reveal_off _ _ _ _ _ _ _ _ c, reveal_off _ _ _ _ _ _ _ _ c]
  by_cases c : shape t' = some (u, none) ∧ ctx.length < 256
  swap
  · rw [afterT, reveal_off _ _ _ _ _ _ _ _ c]
    refine (mean_congr _ fun w hw => ?_).trans_le (H _ t t' h)
    exact reveal_off _ _ _ _ _ _ _ _ (by rwa [shape_law t w hw, shape_like h])
  rcases t' with _ | ⟨k, _ | _⟩ <;> try cases c.1
  obtain rfl : t = some (k, none) := h.2.resolve_right fun ⟨_, _, _, _, _, e, _⟩ => by cases e
  rw [afterT, reveal_on _ _ _ _ _ _ _ _ ⟨rfl, c.2⟩]
  by_cases hk : Hidden C' a.i k.S
  · let P := placeOf ℓ a.i k.S.1
    have e : mean (tokLaw C' grp.A a.i (some (k, none))) (afterT C' g (written b f) grp a room _ K Ψ) =
        mean ((pairsLaw W P).bind fun p => (lateLaw ℓ).map (p, ·)) fun z =>
          revealing C' g (written b f) grp a room K Ψ (late (paired grp.A P k z.1) z.2) := by
      simp only [tokLaw, hk, if_true, mean_bind, mean_map]
      exact congrArg _ (funext fun p => congrArg _ (funext fun z => reveal_on _ _ _ _ _ _ _ _ ⟨rfl, c.2⟩))
    rw [e]
    refine mix_ite (c := cms a.i = k.cm) (mix_ev fun r => mix_ev (p := look _ (.ct grp.gid r.1.bytes k.S pick (cms ·) sealed)) fun y => ?_) (gone' H _ _)
    refine mix_ite (c := room.bind y.1 = true) (d := inferInstance) ?_ (gone' H _ (none, [], false, y.2))
    refine mix_mean (p := fixed g ((written b f).sign a.i a.ks (signed grp.gid (_root_.Rime.number a.i) y.1) k.rnd)) fun s => ?_
    rcases s with _ | sig
    · exact gone' H _ (none, [], false, y.2)
    simp only [Option.elim_some, show ∀ p z, Hidden C' a.i (late (paired grp.A P k p) z).S from fun _ _ => hk, hk, if_true, mean_bind, mean_map]
    refine le_of_eq_of_le ?_ (showing_le g grp a y.2 b f H hk ⟨r.1, pick, y.1, cms, sealed⟩ rfl sig)
    exact congrArg _ (funext fun p => congrArg _ (funext fun z => ev_pure ..))
  · simp only [tokLaw, hk, if_false, mean_pure]
    rw [afterT, reveal_on _ _ _ _ _ _ _ _ ⟨rfl, c.2⟩]
    refine ite_le_ite' (ev_mono fun r => ev_mono fun y => ite_le_ite' (mean_mono _ fun s _ => ?_) (gone H _)) (gone H _)
    rcases s with _ | sig
    · exact gone H _
    simp only [Option.elim_some, hk, if_false, ev_pure]
    refine ev_mono fun w => ?_
    simpa only [tokLaw, hk, if_false, mean_pure] using H _ (some (k, some _)) _ (like_refl ..)
end Rime.Sess.Renew
