import Ml87.Glaze.Centred.Proof.Plants.NamesReads
-- A copy of `Glaze.Centred.Proof.Plants.NamesStore` at the constants of ML-DSA-87.
/-! # The name of a key: the call that stores a key -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Naming
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {R R₀ : ℕ} {α β : Type} {C : Finset (Party Γ.ρ)}
variable {σ : Type} {z : Stock Γ π R₀} {u : Link Γ R₀ → Shared32} {H : (x : Ext D R) → σ → PMF (x.Ans × σ)} {test : ℕ → Pair → Prop} {U : PieceSet Γ.ρ} {n₀ : Numbers}
  {Qr Q n : ℕ} {X : Fin R → Full Γ} {κ : Fin R → PairKeys Γ.ρ} {m m' : Mach π D R} {b b' : Notes π Γ.ρ} {TL TR TL' TR' : Table π Γ R₀}
variable {a aL aR aL' aR' : Extra D R} {o : σ} {e : ℝ≥0∞} {W : Safe π Γ R₀ × σ → ℝ≥0∞}

theorem Tidy.sid {i r} (h : Tidy C (tweak m a) b) (fine : b.Fine C 5) (mine : m.Mine i r) : (b.sec (i, r.cm)).sid = some r.sid :=
  (fine.owner ..).1 ((congrFun h.owner _).symm.trans mine.1)
/-- Level 4 reads the pair keys of `i`. -/
theorem pairs_le {K i cm sid kid} (fine : b.Fine C 5) (hi : i ∉ C) (hs : (b.sec (i, cm)).sid = some sid) (blind : Blind W)
    (hK : ∀ G x, K (.pub (.pair kid G x)) ∧ K (.cell sid (.pair kid G))) (tw : Twin TL TR) {F} (h : ∀ v TL' TR', Read K (TL, TR) (TL', TR') →
      (∀ κ, Holds C κ b TL TR sid kid → v = fun l => κ (min i l) (max i l)) → F (v, (b, TL'), o) ≤ W ((b, TR'), o) + e) :
    val (world C 5 z u H) early₁ (each _ fun l => fetch C i cm (.pair kid {i, l}) : Code π D R _) F ((b, TL), o) ≤ W ((b, TR), o) + e := by
  refine each_side (K := K) (Φ := fun l v _ => ∀ κ, Holds C κ b TL TR sid kid → v = κ (min i l) (max i l)) (fun _ _ _ _ _ => id)
    (Le := fun q p P => ∀ F, (∀ v p', P v p' → F (v, (b, p'.1), o) ≤ W ((b, p'.2), o) + e) → val (world C 5 z u H) early₁ q F ((b, p.1), o) ≤ W ((b, p.2), o) + e)
    (fun v p P c F d => (val_pure _).trans_le (d v p c)) (fun q g p P c F d => (val_seq ..).trans_le (c _ fun v p' f => f F d)) (fun l p P rd c F d => ?_)
    (p := (TL, TR)) (P := fun v p' => Read K (TL, TR) p' ∧ ∀ κ, Holds C κ b TL TR sid kid → v = fun l => κ (min i l) (max i l)) (.refl tw) (fun v p' rd c => ⟨rd, fun κ g => funext fun l => c l κ g⟩) F fun v p' c => h v _ _ c.1 c.2
  unfold fetch; split
  · next apart =>
    refine (val_use hs ..).trans (ro_left (y := .cell sid (.pair kid {i, l})) rd.twin trivial (hK _ 0).2 fun v TL' r' g => d v (TL', p.2) (c _ _ r' fun κ ho => ?_))
    exact Option.some.inj (g.symm.trans (r'.left _ _ (rd.left _ _ ((ho i hi l).1 fun m => disjoint_left.1 apart (by simp [Use.group]) m))))
  · next mixed =>
    have hl : l ∈ C := by simpa [Use.group, hi] using mixed
    rw [val_seq, val_root hs, if_pos ⟨hi, mixed⟩, blind (.pub (.root sid {i, l} (among (b.sec (i, cm)).seeds {i, l}))) (by simp), ← mean_add_const]
    refine ro_both (K := K) rd.twin id False.elim fun x TL₁ TR₁ r₁ g₁ => ?_
    refine (val_pub (.pair kid {i, l} x) ..).trans_le ?_
    rw [blind (.pub (.pair kid {i, l} x)) (by simp), ← mean_add_const]
    refine ro_both (TL := TL₁) (TR := TR₁) (K := K) r₁.twin id (fun _ => (hK {i, l} x).1) fun v TL₂ TR₂ r₂ g₂ => ?_
    refine d v (TL₂, TR₂) (c _ _ (r₁.trans r₂) fun κ ho => ?_)
    obtain ⟨cm', x', s₁, s₂, s₃⟩ := (ho i hi l).2 hl
    cases ((fine.owner ..).2 hs).symm.trans ((fine.owner ..).2 s₁)
    cases g₁.symm.trans (r₁.right _ _ (rd.right _ _ s₂))
    exact Option.some.inj (g₂.symm.trans (r₂.right _ _ (r₁.right _ _ (rd.right _ _ s₃))))

theorem keyOf_tweak {j} (hj : j = 4 ∨ j = 5) (i r) : keyOf j (rekey X κ) (tweak m a) i r = keyOf 4 X m i r := by
  simp only [keyOf, show ¬ j ≤ 2 by omega, show ¬ 4 ≤ 2 by omega, if_false]; rfl
section
variable (i : Party Γ.ρ) (run : ℕ) (r : Run π Γ.ρ) (lst kid : Dig) (v : Residue) (t : Common.Vec 8 Fq)
variable (X m) in
/-- The parts after the call, if it stores the key with the pair keys `pair`. -/
def put (a : Extra D R) (pair : Option (Party Γ.ρ → B32)) : Extra D R := ⟨pair.elim a.stored fun pair => update a.stored i (update (a.stored i) kid (some ((signing D).load
  ((((r.a, t), {}, { key := shift (keyOf 4 X m i r) (centredPair v), pair }), fun _ => none), 0, fun _ => none)))), a.keyed,
  insert ⟨r.sid, lst, r.salt, r.a.1, v, t⟩ a.asked, insert kid a.named⟩
theorem store_left : go C z test U 4 X (.act i run (.store r lst kid v t)) (tweak m a) = pub (.list r.sid r.coms) >>= fun l => pub (.id ⟨r.sid, lst, r.salt, r.a.1, v, t⟩) >>= fun d =>
    stopIf ((l, d) ≠ (lst, kid)) false >>= fun _ => (fun pair => ((), tweak (m.after C (.act i run (.store r lst kid v t)) ()) (put X m i r lst kid v t a (some pair)))) <$>
      each _ fun l => fetch C i r.cm (.pair kid {i, l}) := by
  simp only [go, answer, acting, show 1 ≤ 4 by omega, le_refl, if_true, map_bind, Functor.map_map]; rfl
theorem store_right {k} (hk : m.number r.sid = some k) : go C z test U 5 (rekey X κ) (.act i run (.store r lst kid v t)) (tweak m a) =
    pub (.list r.sid r.coms) >>= fun l => pub (.id ⟨r.sid, lst, r.salt, r.a.1, v, t⟩) >>= fun d => stopIf ((l, d) ≠ (lst, kid)) false >>= fun _ =>
      pure ((), tweak (m.after C (.act i run (.store r lst kid v t)) ()) (put X m i r lst kid v t a (if m.Genuine C r then some fun l => κ k (min i l) (max i l) else none))) := by
  simp only [go, answer, acting, show 1 ≤ 5 by omega, show ¬ 5 ≤ 4 by omega, if_true, if_false, map_bind, map_pure, true_and, show (tweak m a).number r.sid = some k from hk,
    Option.elim_some, keyOf_tweak (.inr rfl)]
  refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg pure (Prod.ext rfl ?_))))
  by_cases g : m.Genuine C r
  · rw [if_pos g, if_pos (show (tweak m a).Genuine C r from g)]; rfl
  · rw [if_neg g, if_neg (show ¬ (tweak m a).Genuine C r from g)]; rfl
end
theorem step_store (i run r lst kid v t) : Step C z u H test U n₀ Qr X (.act i run (.store r lst kid v t)) := by
  intro Q n κ m aL aR b TL TR o FL FR e le tie tidy fine fit ah
  obtain ⟨hi, mine, showed, unfiled, same, fits⟩ := fit
  have echo := (tidy.showed _ showed).1
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 (echoed tidy _ echo)
  let x : Record := ⟨r.sid, lst, r.salt, r.a.1, v, t⟩
  let m' := m.after C (.act i run (.store r lst kid v t)) ()
  let put := put X m i r lst kid v t
  let own : Option (Party Γ.ρ → B32) := if m.Genuine C r then some fun l => κ k (min i l) (max i l) else none
  have nx : Next X m m' := .same rfl rfl rfl rfl
  let K (y : Low π Γ R₀) : Prop := y = .pub (.id x) ∨ (∃ G w, y = .pub (.pair kid G w)) ∨ ∃ G, y = .cell r.sid (.pair kid G)
  refine le_trans ?_ (add_le_add_right le_self_add _)
  simp only [store_left, store_right _ _ _ _ _ _ _ hk, show ∀ κ', mix m κ κ' k = κ k from fun _ => if_pos ⟨_, hk, echo⟩, val_seq, val_pure, val_map]
  refine pub_both (K := K) tie.twin False.elim fun l TL₁ TR₁ r₁ g₁ => pub_both (K := K) r₁.twin (fun _ => .inl rfl) fun d TL₂ TR₂ r₂ g₂ => stop_both fun eq => ?_
  obtain ⟨rfl, rfl⟩ : l = lst ∧ d = kid := by simpa using eq
  refine pairs_le (K := K) fine hi (Tidy.sid tidy fine mine) (.mean _ fun κ' => ah.right (mix m κ κ') ((), tweak m' (put aR own)))
    (fun G w => ⟨.inr (.inl ⟨_, _, rfl⟩), .inr (.inr ⟨_, rfl⟩)⟩) r₂.twin fun pair TL₃ TR₃ r₃ g₃ => ?_
  rw [← nx.mix (echoed tidy)]
  refine ah.le _ _ _ _ _ _ _ _ _ (tie.read nx (echoed tidy) fine ((r₁.trans r₂).trans r₃) (fun l' kid' c => ?_) ?_ ?_ ?_ (Set.subset_insert ..) (Set.subset_insert ..)
    (room_le tie.room le (.inr ⟨by simp [cost], _, rfl⟩)))
  rotate_left
  · rintro _ _ _ (⟨⟨⟩⟩ | ⟨_, _, ⟨⟩⟩ | ⟨_, ⟨⟩⟩); exact .inl rfl
  · rintro _ _ _ (⟨⟨⟩⟩ | ⟨_, _, ⟨⟩⟩ | ⟨_, ⟨⟩⟩); exact .inl rfl
  · rintro _ (⟨⟨⟩⟩ | ⟨_, _, ⟨⟩⟩ | ⟨_, ⟨⟩⟩); exact .inl rfl
  have off (a : Extra D R) (p) (ne : (l', kid') ≠ (i, d)) : (put a p).stored l' kid' = a.stored l' kid' := by
    rcases p with _ | p
    · rfl
    by_cases f : l' = i
    · subst f; exact (congrFun (update_self ..) _).trans (update_of_ne (fun g => ne (by rw [g])) ..)
    · exact congrFun (update_of_ne f ..) _
  by_cases ne : (l', kid') = (i, d)
  swap
  · rw [off _ _ ne, off _ _ ne]; exact tie.stored _ _ (c.resolve_right fun g => ne g.2)
  cases ne
  have g : m.Genuine C r := c.elim (fun c => let ⟨x', p, q⟩ := tidy.kept _ _ c; (unfiled (by cases same x' p; exact q)).elim) (·.1)
  obtain ⟨ec, he, coms⟩ := g.1
  have a := tie.seeded _ _ _ hk mine.2
  obtain ⟨salt, lst', kid', s₁, s₂, s₃, s₄⟩ := tie.fixed _ k ec v t hk he (by rw [← show r.a = _ from a]; exact fits g)
  obtain rfl : r.salt = salt := congrArg Prod.fst (Option.some.inj (mine.2.symm.trans s₁))
  rw [← show r.a = _ from a] at s₃
  cases (coms ▸ r₁.right _ _ s₂).symm.trans g₁
  cases (r₂.right _ _ (r₁.right _ _ s₃)).symm.trans g₂
  have rd := r₁.trans r₂
  rw [g₃ _ (s₄.stays fine (fun f => ⟨f, fun y v _ => rd.right y v, fun _ _ c => ⟨c, rfl⟩⟩) (fun _ _ _ => rd.right _ _) fun _ _ => rd.left _ _)]
  simp only [put, Naming.put, own, if_pos g, Option.elim_some, update_self]

end Glaze.Game.Generated.Plants.Naming
