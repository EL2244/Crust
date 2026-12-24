import MoulinUnaided.Proof.Whole.Channels.KeyRows
import MoulinUnaided.Proof.Whole.Committees.KeyBridgeBase
import MoulinUnaided.Proof.Whole.Committees.KeyCount
open Common
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.OnHosts
open Classical Finset Function
open scoped ENNReal
open Common (ofCoins Tab)
open Common (Game onBelow Nothing)
open Common.Hop (Weigh)
open Common.Hop (spends_mono)
open Common.Hop.Made (spends_up)
variable {G : Moulin.Engine.Setup} {T : Kinds} {α β ι Q' D : Type} {R' : Q' → Type} {I Q₀ : Type} {R₀ : Q₀ → Type} {N : Hosts G}
  {B : Net G T I R₀} {K : Kem} {nb : ℕ} {f : Public N → Prf G T} {a m n : ℕ}

theorem plain_reads : (plain (α := α) N K nb f B).Reads Up.isOra B.free (fun _ => ()) (fun _ => fun
    | .ora x => if B.free x then (fun r : R₀ x => some r) <$> call (Sum.inl x) else pure none
    | .go .. | .key .. | .aside .. => pure none | .outside .. => pure 0 | .seat _ => pure ()) id := by
  refine ⟨fun s x hx => ?_, fun t x j hx => ?_⟩ <;> rcases x with _ | _ | _ | x | _ | _ <;> try cases hx
  · simp only [plain, layer]; split_ifs <;> rfl
  · dsimp only; split_ifs with h
    exacts [⟨h, le_rfl, fun _ => trivial⟩, trivial]
theorem plain_steps {c : Q₀ ⊕ Ora N T → Bool} {w s : ℕ} (hs : ∀ y, (c (.inr y)).toNat ≤ s)
    (hw : ∀ x u v, Wt (fun y => (c (.inl y)).toNat) (B.aim x u) w ∧ Wt (fun y => (c (.inl y)).toNat) (B.go x v u) w) :
    (plain (α := α) N K nb f B).Steps Up.isOra c (fun _ => True) (2 * w + s * 1024) := by
  refine ⟨fun _ => trivial, fun x t hx _ => ?_, fun _ _ _ => trivial⟩
  rw [plain_host]
  have net {γ : Type} {p : Coin.Prog Q₀ R₀ γ} (h : Wt (fun y => (c (.inl y)).toNat) p w) : Law.Spends c
      ((ofCoins p).via fun y => (call (Sum.inl y) : Prog _ (Two R₀ Ora.Reply) _)) w fun _ _ => True :=
    via_wt (by exact fun y => ⟨le_rfl, fun _ => trivial⟩) h
  refine Law.spends_map.2 ((serve_wt (I := fun _ => True) (φ := fun _ => 0) (v := heft 0 0) (w := fun y : Low B N =>
    heft w s y + match y with | .ora _ => 1 | _ => 0) (fun y z _ => ?_) ?_ (wt_layer x hx _) trivial).imp fun _ _ _ => trivial)
  · cases y with
    | aim y => exact Law.spends_map.2 ((net (hw y _ 0).1).imp fun _ _ _ => ⟨trivial, Nat.zero_le _⟩)
    | go y v => exact Law.spends_map.2 ((net (hw y _ v).2).imp fun _ _ _ => ⟨trivial, Nat.zero_le _⟩)
    | ora y => exact ⟨Bool.toNat_le _, fun _ => ⟨trivial, Nat.zero_le _⟩⟩
    | logged | sealed | refit => exact ⟨trivial, Nat.zero_le _⟩
    | svc y =>
      refine Law.spends_map.2 ((via_wt (w := fun _ => s) (fun y => ?_) (wt_scale (wt_vault ..))).imp
        fun _ _ _ => ⟨trivial, Nat.zero_le _⟩)
      cases y
      exacts [trivial, ⟨hs _, fun _ => trivial⟩, ⟨hs _, fun _ => trivial⟩]
  · exact wt_quiet (wt_layer (a := w) (s := s) x hx _) (quiet_layer x hx _)

variable {Λ : Layer I R₀ α (Public N) Nothing Bool} {S : Sight B Λ.σ} {level : ℕ} {start : ι → Above Λ T R' (Drawn N)}
  {ora : Drawn N → (y : Ora N T) → Above Λ T R' y.Reply} {o' : Q' → Bool}
theorem inside_map {γ : Type} (k : β → γ) (p : Prog (Empty ⊕ Λ.Z) (Two Nothing Λ.V) β) :
    (inside Λ (k <$> p) : Above Λ T R' γ) = k <$> inside Λ p := by
  induction p with
  | ret => rfl
  | draw q c ih => exact congrArg _ (funext ih)
  | ask y c ih => cases y with
    | inl e => exact e.elim
    | inr z => exact congrArg _ (funext ih)
theorem weigh_inside {k : ℕ} {p : Prog (Empty ⊕ Λ.Z) (Two Nothing Λ.V) β} (h : Weigh (fun _ => false) k p n) :
    Weigh o' k (inside Λ p : Above Λ T R' β) n := by
  induction p generalizing n with
  | ret => trivial
  | draw q c ih => exact h
  | ask y c ih => cases y with
    | inl e => exact e.elim
    | inr z => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem spends_inside {c : Q' ⊕ Λ.Z ⊕ Ora N T → Bool} {c₀ : Empty ⊕ Λ.Z → Bool} (hc : ∀ z, c (.inr (.inl z)) = c₀ (.inr z))
    {P : β → ℕ → Prop} {p : Prog (Empty ⊕ Λ.Z) (Two Nothing Λ.V) β} (h : Law.Spends c₀ p n P) :
    Law.Spends c (inside Λ p : Above Λ T R' β) n P := by
  induction p generalizing n with
  | ret => exact h
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask y k ih => cases y with
    | inl e => exact e.elim
    | inr z => exact ⟨hc z ▸ h.1, fun r => ih r (hc z ▸ h.2 r)⟩
theorem atop_ora {x : Q₀} {s} {p} (h : B.free x → Λ.host x s.2.2.2.1 = (·, s.2.2.2.1) <$> p) :
    (atop K nb f Λ S level start ora).host (.ora x) s =
      (·, s) <$> if B.free x then (fun r : R₀ x => some r) <$> inside Λ p else pure none := by
  simp only [atop, layer]
  split_ifs with hx
  · show _ <$> Prog.bind (_ <$> inside Λ (Λ.host x s.2.2.2.1)) _ = _
    rw [h hx, inside_map]
    generalize inside Λ p = q
    induction q with
    | ret => rfl
    | draw q c ih => exact congrArg _ (funext ih)
    | ask y c ih => exact congrArg _ (funext ih)
  · rfl
theorem weigh_ora {x : Q₀} {p} {k : ℕ} (h : B.free x → Weigh (fun _ => false) k p n) :
    Weigh o' k (if B.free x then (fun r : R₀ x => some r) <$> inside Λ p else pure none : Above Λ T R' _) n := by
  split_ifs with hx
  exacts [Hop.Pass.weigh_bind (m' := 0) (weigh_inside (h hx)) fun _ => trivial, trivial]
theorem passing : Passing := fun G T I Q₀ α R₀ N K nb f => ⟨fun B w m h => ⟨⟨_, plain_reads⟩,
    one_mul 1024 ▸ plain_steps (fun _ => le_rfl) fun x u v => ⟨wt_of_calls (h x u).1, wt_of_calls ((h x u).2.2 v).1⟩,
    (show 2 * m + 0 * 1024 = 2 * m by simp) ▸ plain_steps (fun _ => le_rfl)
      fun x u v => ⟨wt_of_calls (h x u).2.1, wt_of_calls ((h x u).2.2 v).2⟩⟩, fun Λ B S c h ι Q' R' level start ora x s hx => by
  rcases x with _ | _ | _ | x | _ | _ <;> try cases hx
  by_cases hf : B.free x
  · obtain ⟨p, e, hp⟩ := h x s.2.2.2.1 hf
    exact ⟨_, atop_ora fun _ => e, fun k => weigh_ora fun _ => hp k⟩
  · exact ⟨_, atop_ora (p := Prod.fst <$> Λ.host x s.2.2.2.1) fun h => absurd h hf, fun k => weigh_ora fun h => absurd h hf⟩⟩
theorem atop_spends {c : Q' ⊕ Λ.Z ⊕ Ora N T → Bool} {c₀ : Empty ⊕ Λ.Z → Bool} (hc : ∀ z, c (.inr (.inl z)) = c₀ (.inr z))
    {Inv : Λ.σ → Prop} {φ : Λ.σ → ℕ} {w v : Q₀ → ℕ} {s e : ℕ}
    (hh : ∀ x z, Inv z → Law.Spends c₀ (Λ.host x z) (w x) fun r _ => Inv r.2 ∧ φ r.2 ≤ φ z + v x)
    (hw : ∀ x u y, Wt w (B.aim x u) n ∧ Wt w (B.go x y u) n) (hv : ∀ x u y, Wt v (B.aim x u) e ∧ Wt v (B.go x y u) e)
    (hr : ∀ x t j π r z, Inv z → Inv (S.refit x t j π (r, z)).2 ∧ φ (S.refit x t j π (r, z)).2 ≤ φ z)
    (ho : ∀ k y, Law.Calls c (ora k y) s) (x : Up B N) (hx : ¬ x.isOra) (t) (ht : Inv t.2.2.2.1) :
    Law.Spends c ((atop K nb f Λ S level start ora).host x t) (2 * n + s * most true)
      fun r _ => Inv r.2.2.2.2.1 ∧ φ r.2.2.2.2.1 ≤ φ t.2.2.2.1 + 2 * e := by
  rw [atop_host]
  refine Law.spends_map.2 (serve_wt (I := fun z : B.μ × Λ.σ × Vault N T => Inv z.2.1) (φ := fun z => φ z.2.1)
    (w := fun y : Low B N => heft n s y + match y with | .ora x => w x | _ => 0)
    (v := fun y : Low B N => heft e 0 y + match y with | .ora x => v x | _ => 0) (fun y ⟨u, z, k⟩ hz => ?_)
    (wt_quiet (wt_layer x hx _) (quiet_layer x hx _)) ((wt_quiet (wt_layer x hx _) (quiet_layer x hx _)).mono (by simp)) ht)
  cases y with
  | aim y => exact Law.spends_map.2 (spends_inside hc (serve_wt hh (hw y u 0).1 (hv y u 0).1 hz))
  | go y b => exact Law.spends_map.2 (spends_inside hc (serve_wt hh (hw y u b).2 (hv y u b).2 hz))
  | ora y => exact Law.spends_map.2 (spends_inside hc (by simpa [heft] using hh y z hz))
  | logged | sealed => exact ⟨hz, Nat.le_add_right ..⟩
  | refit => exact (hr _ _ _ _ _ z hz).imp_right fun h => h.trans (Nat.le_add_right ..)
  | svc y => exact Law.spends_map.2 ((via_wt (ho _) (wt_scale (wt_vault ..))).imp fun _ _ _ => ⟨hz, Nat.le_add_right ..⟩)
theorem spends_none {P : β → Prop} {p : Prog (Empty ⊕ Λ.Z) (Two Nothing Λ.V) β} (h : ∀ b, P b) :
    Law.Spends (fun _ => false) p n fun b _ => P b := by
  induction p with
  | ret b => exact h b
  | draw q k ih => exact fun b _ => ih b
  | ask y k ih => exact ⟨Nat.zero_le _, ih⟩
theorem atop_below (hs : ∀ i, Law.Calls (onBelow fun _ => true) (start i) 0) (ho : ∀ k y, Law.Calls (onBelow fun _ => true) (ora k y) 1) :
    (atop K nb f Λ S level start ora).Steps Up.isOra (onBelow fun _ => true) (fun _ => True) (most true) := by
  refine ⟨fun i => ?_, fun x t hx _ => ?_, fun y t _ => ?_⟩
  · refine Law.spends_bind.2 (spends_up (Law.calls_iff.1 (hs i)) (Nat.zero_le _) fun k j _ l => ?_)
    exact Law.spends_bind.2 (spends_inside (c₀ := fun _ => false) (fun _ => rfl) (spends_none fun _ => trivial))
  · exact spends_mono ((atop_spends (c₀ := fun _ => false) (fun _ => rfl) (Inv := fun _ => True) (φ := fun _ => 0) (w := fun _ => 0)
      (v := fun _ => 0) (n := 0) (e := 0) (fun x z _ => spends_none fun _ => ⟨trivial, le_rfl⟩) (fun _ _ _ => ⟨wt_zero _, wt_zero _⟩)
      (fun _ _ _ => ⟨wt_zero _, wt_zero _⟩) (fun _ _ _ _ _ _ _ => ⟨trivial, le_rfl⟩) ho x hx t trivial).imp fun _ _ _ => trivial) (by omega)
  · exact Law.calls_iff.2 (Law.spends_map.2 (spends_inside (c₀ := fun _ => false) (fun _ => rfl) (spends_none fun _ => trivial)))

end MoulinUnaided.Whole.Pairwise.OnHosts
