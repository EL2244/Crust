import Proof.Shrincs.Pure
/-! Signatures that a key issues are accepted. -/
open Sylvanite Classical
noncomputable section
namespace Upgrade.ManyKeys.Key
open Scheme
variable {V : Type} {K : Key V} (w : K.World)

theorem val_hash {p t} (h : K.dfn p = .hash t) : val w p = w.H (.hash t fun i => val w (K.ins t i)) := by
  rw [val]; split <;> simp_all
  subst h; rfl
theorem val_prf {p a} (h : K.dfn p = .prf a) : val w p = w.H (.prf (w.seed (K.seedV a)) a) := by
  rw [val]; split <;> simp_all
  subst h; rfl
theorem val_const {p v} (h : K.dfn p = .const v) : val w p = v := by
  rw [val]; split <;> simp_all

variable {v : K.Pos → V}
theorem evalP_val : ∀ pl : K.P, Fits pl → (∀ t, Calls t pl → K.Own t) → (∀ p, Reads p pl → v p = val w p) →
    evalP w.H v pl = val w (pos pl)
  | .given p, _, _, r => r p rfl
  | .hash t k, f, c, r => by
    rw [pos, val_hash w (c t (.inl rfl)), evalP]
    congr 2; funext i
    rw [evalP_val _ (f i).2 (fun t h => c t (.inr ⟨i, h⟩)) (fun p h => r p ⟨i, h⟩), (f i).1]

theorem evalP_chain (k c d) (h : v (K.link k c d) = val w (K.link k c d)) (j) (le : d ≤ j) :
    evalP w.H v (chain k c d j) = val w (K.link k c j) := by
  induction j using Fin.induction with
  | zero => obtain rfl : d = 0 := Fin.le_zero_iff.1 le
            exact h
  | succ j ih =>
    rw [chain, Fin.induction_succ]
    split_ifs with e
    · exact e ▸ h
    · rw [val_hash w (K.next k c j).1, evalP]
      congr 2; funext i
      rw [(K.next k c j).2.2]
      exact ih (by rw [Fin.le_def] at *; simp [Fin.ext_iff] at *; omega)

theorem evalP_climb : ∀ (l : List (Σ t, Fin (K.ar t))) (x : K.P) (p r), K.Climbs p l r → (∀ e ∈ l, K.Own e.1) →
    (∀ e ∈ l, ∀ j ≠ e.2, v (K.ins e.1 j) = val w (K.ins e.1 j)) → evalP w.H v x = val w p →
    evalP w.H v (climb l x) = val w r
  | [], _, _, _, c, _, _, h => c ▸ h
  | ⟨t, i⟩ :: l, x, p, r, c, o, s, h => by
    refine evalP_climb l _ _ r c.2.2 (fun e m => o e (.tail _ m)) (fun e m => s e (.tail _ m)) ?_
    rw [val_hash w (o _ (.head _)), evalP]
    congr 2; funext j
    split_ifs with e
    · rw [h, e, c.1]
    · exact s _ (.head _) j e

variable [Inhabited V]
theorem place_map (f : K.Pos → V) (pad) : ∀ ord p, p ∈ ord → place (S := K.toScheme) ord (ord.map f ++ pad) p = f p
  | a :: ord, p, h => by
    by_cases e : p = a
    · simp [place, e]
    · have := place_map f pad ord p ((List.mem_cons.1 h).resolve_left e)
      simpa [place, List.lookup_cons, beq_false_of_ne e] using this

theorem rootP_map {pl : K.P} {ord pad r} (h : ∀ v, (∀ p ∈ ord, v p = val w p) → evalP w.H v pl = r) :
    rootP w.H pl ord pad (ord.map (val w) ++ pad) = some r := by
  rw [rootP, ite_eq_left (by rw [List.map_congr_left (place_map _ pad ord)]), h _ (place_map _ pad ord)]

/-- The key's links at any accepted digits lead to the root of its tree. -/
theorem layerP_links {k x c y} (live : K.Live k) (this : digitsP w.H k x c = some y) :
    layerP w.H k x (c, (order k y).map (val w)) = some (val w (K.top k)) := by
  rw [layerP, this, Option.bind_some, ← List.append_nil (List.map _ _)]
  refine rootP_map w fun v hv => evalP_climb w _ _ _ _ (K.climbs k) live.2 (fun e m j ne => hv _ ?_) ?_
  · simp only [order, siblings, List.mem_append, List.mem_flatMap, List.mem_map]
    exact .inr ⟨e, m, j, by simpa using ne, rfl⟩
  · rw [val_hash w live.1, evalP]
    congr 2; funext c
    rw [K.last]
    exact evalP_chain w k c _ (hv _ (by simp [order])) _ (Fin.le_last _)

theorem layerP_sign {k x l} (live : K.Live k) (h : signLayer w k x = some l) :
    layerP w.H k x l = some (val w (K.top k)) := by
  obtain ⟨⟨c, y⟩, g, rfl⟩ := Option.map_eq_some_iff.1 h
  refine layerP_links w live ?_
  unfold grind at g
  split_ifs at g with e <;> obtain ⟨z, a, b⟩ := Option.map_eq_some_iff.1 g <;> cases b
  · have := List.find?_some a
    simp only [decide_eq_true_eq] at this
    simp [digitsP, e, this]
  · simp [digitsP, e, a]

theorem layersP_sign : ∀ (ks : List K.KL) (p r ls), K.Stacks p ks r → (∀ k ∈ ks, K.Live (.inl k)) →
    (ks.mapM fun k => signLayer w (.inl k) (.inl (val w (K.signs k)))) = some ls →
    layersP w.H ks (val w p) ls = some (val w r)
  | [], _, _, _, s, _, h => by cases h; exact congrArg _ (congrArg _ s)
  | k :: ks, p, r, ls, s, o, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨l, a, ls, b, rfl⟩ := h
    rw [layersP, ← s.1, layerP_sign w (o k (.head _)) a]
    exact layersP_sign ks _ r ls s.2 (fun k m => o k (.tail _ m)) b

theorem verify_finishL {m r σ} (u : K.Usable (digestL w m r)) (h : finishL w r (digestL w m r) = some σ) :
    verifyP w.H (roots w) m σ = true := by
  obtain ⟨ls, a, rfl⟩ := Option.map_eq_some_iff.1 h
  have := rootP_map w (ord := K.opens (digestL w m r)) (pad := K.pad (digestL w m r)) fun v hv =>
    evalP_val w _ (K.fits _ u.1) u.2.1 fun p r => hv p ((K.reads _ p u.1).1.2 r)
  have b := layersP_sign w _ _ _ ls (K.stacked _ u.1) u.2.2 a
  unfold digestL at *
  simp only [verifyP, u.1, this, Option.bind_some, b, ite_true, decide_eq_true_eq]; rfl

theorem verify_signF {p m σ} (live : K.Live (.inr p)) (h : signF w p m = some σ) :
    verifyP w.H (roots w) m σ = true := by
  obtain ⟨l, a, rfl⟩ := Option.map_eq_some_iff.1 h
  simp only [verifyP, layerP_sign w live a, K.topF, decide_eq_true_eq]; rfl

/-- Every signature that the game returns is accepted. -/
theorem answer_verifies (s : K.Past) (m σ) :
    (∀ b, answer w s (.signL m) = (some σ, b) → verifyP w.H (roots w) m σ = true) ∧
    ∀ p, answer w s (.signF p m) = some σ → verifyP w.H (roots w) m σ = true := by
  refine ⟨fun b h => ?_, fun p h => ?_⟩ <;> simp only [answer] at h <;> split_ifs at h with c
  · split at h
    swap; · cases h
    rename_i r e
    exact verify_finishL w (by simpa using List.find?_some e) (congrArg Prod.fst h)
  · cases h
  · exact verify_signF w c.1 h

end Upgrade.ManyKeys.Key
