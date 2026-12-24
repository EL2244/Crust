import Rime.Proof.Functions
import Rime.Proof.OpenForm.Step
open Common
noncomputable section
namespace Rime.OpenForm.Blame
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Open
variable {ℓ : Line} {W : World ℓ.n} {τ : Table ℓ W} {g : Group (setting ℓ W)} {a : Held (setting ℓ W)}
attribute [local irreducible] sumTest cells choose gaussianSample short dec steerAt each le xor live encodeHigh Common.image
theorem can_hash (x : Open.Point ℓ W) (b) : Can τ (hash x) b ↔ b = seen τ a (.h x) := Iff.rfl
theorem can_content (S c x) : Can τ (content g S c) x ↔ x = cont (seen τ a) g S c := by
  have h : NoDraw (content g S c) :=
    still_bind (still_digest (fun _ => still_call _) _ _) fun _ => still_bind (still_call _) fun _ => still_pure _
  rw [can_ev h, content, ev_bind, ev_digest]; rfl
theorem excuse_le {P : Place} {c N x xi U R} (h : floorRule P c N x xi U R = .excuse) : P.Phi ≤ U := by
  unfold floorRule floorOn at h
  by_contra hU
  simp only [not_le.1 hU, if_true] at h
  split at h <;> cases h
attribute [local irreducible] floorRule
theorem outcome_spec (a : Share (setting ℓ W)) (S v k c U R) {r} (e : r = outcome g a S v k c U R) : r.1 ≠ .idle ∧
    (∀ z, r.1 = .answer z → r.2 = centred (g.A.app (modq z) - scale c (rowImage g a.i S) - decodeHigh (v.high g.A k)) ∧
      short (placeOf ℓ a.i S.1) z r.2) ∧ ∀ cs, r.1 = .excuse cs → cs = (v.seed k).2 ∧ (placeOf ℓ a.i S.1).Phi ≤ U := by
  unfold outcome at e
  dsimp only at e
  generalize e' : floorRule (placeOf ℓ a.i S.1) c (shareOf a.E a.i S) ((v.nonce k).getD 0) (dither (v.dv.getD 0) k) U R = x at e
  cases x with
  | accept =>
    dsimp only at e
    split_ifs at e with h <;> subst e
    · exact ⟨nofun, fun z hz => by obtain rfl := Outcome.answer.inj hz; dsimp only; exact ⟨Eq.refl _, h⟩, nofun⟩
    · exact ⟨nofun, nofun, nofun⟩
  | excuse => subst e; exact ⟨nofun, nofun, fun cs h => by cases h; exact ⟨rfl, excuse_le e'⟩⟩
  | mark => subst e; exact ⟨nofun, nofun, nofun⟩
attribute [local irreducible] outcome
theorem pos_t {S : SignerSet (setting ℓ W)} {i : Fin ℓ.n} (h : i ∈ S.1) : 0 < ℓ.t :=
  (card_pos.2 ⟨i, h⟩).trans_eq S.2
theorem judge_commit {k : Token ℓ W} (hu : uOf (seen τ a) g a.toShare k.f = k.u) {salt S b u' ok}
    (h : let x := keptOf (seen τ a) g a.toShare k; Can τ (judge none g a.i (.commit k.u salt S) b (.commit (x.1, x.2.1, x.2.2, u'))) ok) :
    ok := by
  simp only [judge] at h
  obtain ⟨d, h1, h2⟩ := (can_bind ..).1 h
  rw [can_hash (a := a)] at h1; rw [can_pure] at h2; subst h1 h2
  exact .inr hu
theorem judge_reveal {k : Token ℓ W} (hi : a.i ∈ k.S.1) (hn : ∀ j, ((vals (seen τ a) g a.toShare k).nonce j).isSome)
    (hv : g.vs a.i = some (W.identity.gen a.ks).1) {c : Asked ℓ} {sig x u pick cms sealed ctx M ok}
    (hs : W.identity.verify (W.identity.gen a.ks).1 (ascii "rime/open-65/session")
      (signed g.gid (number (G := setting ℓ W) a.i) (cont (seen τ a) g k.S c).ct) sig)
    (h : Can τ (judge none g a.i (.reveal u pick cms sealed ctx M)
      (some ⟨k.u, k.salt, k.S, some (keptOf (seen τ a) g a.toShare k), some c, x⟩)
      (.reveal ((vals (seen τ a) g a.toShare k).sd, nsOf (seen τ a) g a.toShare k c.pick, sig))) ok) : ok := by
  simp only [judge, keptOf] at h
  obtain ⟨o, h1, h⟩ := (can_bind ..).1 h
  obtain ⟨y, h2, h⟩ := (can_bind ..).1 h
  obtain ⟨tau, h3, h⟩ := (can_bind ..).1 h
  obtain ⟨l, h4, hf⟩ := (can_bind ..).1 h
  rw [can_hash (a := a)] at h1 h3; rw [can_content (a := a)] at h2; rw [can_pure] at hf
  replace h4 := (can_ev (still_mapM fun _ => by exact fun _ _ => trivial) _).1 h4
  rw [ev_mapM] at h4
  have e : nsOf (seen τ a) g a.toShare k c.pick = (audited ℓ.K c.pick).map fun j => ((vals (seen τ a) g a.toShare k).seed j).1 := by
    unfold nsOf; congr 1; unfold audited; simp
  have ho : o.2 = (vals (seen τ a) g a.toShare k).pad := by rw [h1]; rfl
  subst h2 h3 hf
  refine ⟨by rw [e, List.length_map, length_audited], .inr (by rw [h1]; rfl), .inr fun j => ?_, .inr ⟨_, hv, hs⟩, fun p hp => ?_⟩
  · rw [ho, add_sub_cancel_right, unwrap_wrap (pos_t hi)]; rfl
  · rw [h4, e, List.zip_map_right, List.map_map, List.mem_map] at hp
    obtain ⟨⟨j, j'⟩, hj, rfl⟩ := hp
    obtain rfl : j = j' := by
      rw [List.zip_eq_zipWith, List.zipWith_self, List.mem_map] at hj
      obtain ⟨_, -, hj⟩ := hj; cases hj; rfl
    simp only [comp, Prod.map, id, ev_bind, ev_pure]
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (hn j)
    refine ⟨.inr rfl, .inr ⟨y, hy, ?_⟩⟩
    rw [ho, add_sub_cancel_right, Values.high, hy]; rfl
theorem judge_sign {k : Token ℓ W} (hi : a.i ∈ k.S.1) {c : Asked ℓ} {sd : Fin ℓ.n → Seed} {x u sig ok}
    (hd : sd a.i = (vals (seen τ a) g a.toShare k).sd)
    (hs : sumTest (placeOf ℓ a.i k.S.1) (answersOf (seen τ a) g a.toShare k (cont (seen τ a) g k.S c) sd))
    (h : Can τ (judge none g a.i (.sign u sd sig)
      (some ⟨k.u, k.salt, k.S, some (keptOf (seen τ a) g a.toShare k), some c, x⟩)
      (.sign fun m => (outsOf (seen τ a) g a.toShare k (cont (seen τ a) g k.S c) sd m).1)) ok) : ok := by
  simp only [judge, keptOf] at h
  obtain ⟨y, h1, h⟩ := (can_bind ..).1 h
  rw [can_content (a := a)] at h1; subst h1
  generalize cont (seen τ a) g k.S c = y at *
  obtain ⟨o, h1, h⟩ := (can_bind ..).1 h
  rw [can_ev (still_each fun _ => by split <;> first | trivial | exact fun _ => trivial), ev_each] at h1
  have ho : o = padsOf (seen τ a) g k.S y sd := by rw [h1]; funext j; rw [ev_ite]; rfl
  subst ho
  obtain ⟨p, h2, h⟩ := (can_bind ..).1 h
  rw [picks, can_ev (still_each fun _ => still_steer (fun _ => still_call _) _ _ _ _ _), ev_each] at h2
  have hp : p = picksOf (seen τ a) g k.S y sd := by rw [h2]; funext m; rw [ev_steer]; rfl
  subst hp
  have hw (j) : unwrap (((vals (seen τ a) g a.toShare k).high g.A j).wrap + (vals (seen τ a) g a.toShare k).pad j -
      (padsOf (seen τ a) g k.S y sd a.i).2 j) = some ((vals (seen τ a) g a.toShare k).high g.A j) := by
    have : (padsOf (seen τ a) g k.S y sd a.i).2 = (vals (seen τ a) g a.toShare k).pad := by rw [padsOf, if_pos hi, hd]; rfl
    rw [this, add_sub_cancel_right, unwrap_wrap (pos_t hi)]
  simp only [hw, Option.getD_some] at h
  obtain ⟨per, h3, h⟩ := (can_bind ..).1 h
  rw [can_pure] at h; subst h
  have key (m) (x) (e : picksOf (seen τ a) g k.S y sd m = some x) := outcome_spec (g := g) a.toShare k.S
    (vals (seen τ a) g a.toShare k) (live ℓ.K y.pick m) x.c (le (xor ((vals (seen τ a) g a.toShare k).cell (live ℓ.K y.pick m)).2.2
      (seen τ a (.h (.floor y.ct a.i (live ℓ.K y.pick m))))))
    (le (seen τ a (.own (.coins (vals (seen τ a) g a.toShare k).tau)) (.ofNat _ (live ℓ.K y.pick m))))
    (r := outsOf (seen τ a) g a.toShare k y sd m) (by rw [outsOf, e, Option.elim_some])
  refine ⟨fun m => ?_, .inr ?_⟩
  · have h4 := can_each h3 m
    cases e : picksOf (seen τ a) g k.S y sd m with
    | none =>
      rw [e] at h4; rw [(can_pure _ _).1 h4]
      exact .inr (by rw [outsOf, e]; rfl)
    | some x =>
      have h5 := key m x e
      rw [e] at h4
      generalize outsOf (seen τ a) g a.toShare k y sd m = r at h4 h5
      obtain ⟨_ | z | cs | _, r⟩ := r
      · exact (h5.1 rfl).elim
      · rw [(can_pure _ _).1 h4]; obtain ⟨h6, h7⟩ := h5.2.1 z rfl; exact .inr (h6 ▸ h7)
      · obtain ⟨d, h6, h4⟩ := (can_bind ..).1 h4
        obtain ⟨f, h7, h4⟩ := (can_bind ..).1 h4
        rw [can_hash (a := a)] at h6 h7; rw [(can_pure _ _).1 h4, h6, h7, (h5.2.2 cs rfl).1]
        exact ⟨.inr rfl, .inr (h5.2.2 cs rfl).2⟩
      · rw [(can_pure _ _).1 h4]; trivial
  · refine (congrArg (sumTest _) (List.filterMap_congr fun m _ => ?_)).trans hs
    cases e : picksOf (seen τ a) g k.S y sd m with
    | none => rfl
    | some x =>
      have h5 := key m x e
      generalize outsOf (seen τ a) g a.toShare k y sd m = r at h5
      obtain ⟨_ | z | cs | _, r⟩ := r
      · rfl
      · exact congrArg (fun r => some (x.c, z, r)) (h5.2.1 z rfl).1.symm
      · rfl
      · rfl
end Rime.OpenForm.Blame
