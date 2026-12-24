import MoulinUnaided.Proof.Whole.Channels.VaultLazyBase
import MoulinUnaided.Proof.Whole.Committees.KeyBridgeBase
import MoulinUnaided.Proof.Whole.Kem.MeanUpon
import MoulinUnaided.Whole.Pairwise.KemHosts
open Common Common.Hop MoulinUnaided.Whole.Pairwise.KemCode
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.OnHosts.KemCode
open Classical Finset
open scoped ENNReal
open Common (NoDraw avg laws)
open Common (Layer Game odds)
open Common.Hop (val)
open Common.Hop (eval via_bind via_map)
open MoulinUnaided.Whole.Pairwise.KemCode (Mid fixLow fixMid Frozen FrozenGame Moved Pins tabled call_via via_via serve_stay sided aside_via via_then via_draw via_eval noDraw_bind noDraw_all eval_all read_via run_at across across_of across_le body body_via play_via odds_across chance_across)
variable {G : Moulin.Engine.Setup} {T : Kinds} {I Q Q₀ Q' Q'' α β ι : Type} {R : Q → Type} {R₀ : Q₀ → Type} {R' : Q' → Type} {R'' : Q'' → Type}
  {N : Hosts G} {B : Net G T I R₀}
section
variable {K : Kem} {t : KemCode.Table}
theorem noDraw_made (hK : K.Plain) (fix w) (m : Slot N → Block) : NoDraw (made K fix w m) :=
  KemCode.noDraw_bind (noDraw_all fun _ => hK.1 _) fun _ => KemCode.noDraw_bind (noDraw_all fun _ => hK.2.1 _ _) fun _ => trivial
theorem noDraw_met (hK : K.Plain) (x : Up B N) : NoDraw (met K x) := by
  cases x
  · exact KemCode.noDraw_bind (noDraw_all fun _ => hK.2.1 _ _) fun _ => trivial
  all_goals trivial
theorem eval_made (fix w) (m : Slot N → Block) : eval t.at (made K fix w m) = let pk := fix fun a => ((K.at t).gen (w a)).1
    ⟨pk, fun a => ((K.at t).gen (w a)).2, fun s => (K.at t).enc (pk s.1) (m s)⟩ := by
  simp only [made, eval_bind, eval_pure, eval_all]; rfl
theorem hosts_at (hK : K.Plain) {h : (s : Site) → Prog Q R (Val s)} {r : (x : Q) → Prog Q' R' (R x)}
    (e : ∀ s, (h s).via r = pure (t.at s)) : (hosts (N := N) K h).via r = OnHosts.hosts (K.at t) :=
  congrArg (Prog.draw _) (funext fun _ =>
    (KemCode.via_via ..).trans ((via_eval _ (noDraw_made hK ..) e).trans (congrArg pure (eval_made ..))))
variable (t) in
def sifted : (y : Up B N ⊕ Site) → Prog (Up B N) (Up.Reply B N) (Two (Up.Reply B N) Val y)
  | .inl x => if Fits x then call x else pure (refused x) | .inr s => pure (t.at s)
theorem layer_met (hB : K.Blank) (nb text pk tab) (x : Up B N) (u : Notes N T) :
    layer (eval t.at (met K x)) nb text pk tab x u = layer (K.at t) nb text pk tab x u := by
  cases x with
  | go x e =>
    generalize hK' : eval t.at (met K (.go x e)) = K'
    rw [met, eval_map, eval_all] at hK'
    have key : K'.key = (K.at t).key := hK' ▸ rfl
    have ct : K'.ct = (K.at t).ct := hK' ▸ rfl
    have enc (i) (b : Option (Use N ⊕ Bytes × Block)) {_ : Decidable (i ∈ G.C)} :
        (if i ∈ G.C then some (.inr (K'.enc (e.pk i) (e.seed i))) else b) =
        if i ∈ G.C then some (.inr ((K.at t).enc (e.pk i) (e.seed i))) else b := by
      split_ifs with hi
      · subst hK'
        refine congrArg (fun c => some (Sum.inr c)) ?_
        by_cases h : ∃ j : listed e, (e.pk j, e.seed j) = (e.pk i, e.seed i)
        · exact (dif_pos h).trans (congrArg (fun y : Bytes × Block => eval t.at (K.enc y.1 y.2)) h.choose_spec)
        · have z : e.pk i = [] := by_contra fun z => h ⟨⟨i, mem_filter.2 ⟨hi, z⟩⟩, rfl⟩
          refine (dif_neg h).trans ?_
          show _ = eval t.at (K.enc (e.pk i) _)
          rw [z, hB.1]; rfl
      · rfl
    have a (y u r done) : adds (B := B) (N := N) K' text tab x y e u r done = adds (K.at t) text tab x y e u r done := by
      unfold adds; dsimp only; split <;> first | rfl | simp only [enc]
    have m (y u) : moves (B := B) (N := N) K' text pk tab x y e u = moves (K.at t) text pk tab x y e u := by
      unfold moves; simp only [a, key, ct]
    simp only [layer, m]
  | _ => rfl

end
variable (K : Kem) (Λ : Layer I R₀ α (Public N) Ans Bool) (nb : ℕ) (f : Public N → Prf G T) (S : Sight B Λ.σ) (t : KemCode.Table)
abbrev fixedAt : Layer I R₀ α (Public N) Nothing Bool := closed (pinned Λ t.part)
theorem inside_of_lower (Γ : Layer I R₀ α (Public N) Nothing Bool) (p : Prog Γ.Z Γ.V β) :
    (inside Γ (lower p) : Above Γ T R' β) = p.via fun z => call (Sum.inr (Sum.inl z)) :=
  congrArg _ (raise_lower p)
theorem inside_serve (Γ : Layer I R₀ α (Public N) Nothing Bool) (p : Prog Q₀ R₀ β) (s) :
    (inside Γ (p.serve Γ.host s) : Above Γ T R' _) = p.serve (fun x s => inside Γ (Γ.host x s)) s :=
  (congrArg _ (raise_serve ..)).trans (Hop.via_serve ..)
def Fixes (r : (y : Q' ⊕ (Hash ⊕ Λ.Z) ⊕ Ora N T) → Cells Λ T R'' (Two R' (Two (Two Ans Λ.V) Ora.Reply) y)) : Prop :=
  ∀ z, r (.inr (.inl z)) = (fixLow t.part z).via fun y => call (Sum.inr (Sum.inl y))
theorem fixes_mid : Fixes (N := N) (T := T) (R' := R') Λ t (fixMid t.part) := by
  rintro (z | z)
  · simp only [fixMid, fixLow]
    cases t.part z <;> rfl
  · rfl
variable {K Λ t} {r : (y : Q' ⊕ (Hash ⊕ Λ.Z) ⊕ Ora N T) → Cells Λ T R'' (Two R' (Two (Two Ans Λ.V) Ora.Reply) y)}
theorem Fixes.pins (h : Fixes Λ t r) : Pins t fun z => (cell Λ z).via r := fun z v e => by
  refine (call_via ..).trans ((h (.inl z)).trans ?_)
  rw [fixLow, e]; rfl
theorem Fixes.inside (h : Fixes Λ t r) (p : KemCode.Low Λ.V β) {g} (e : ∀ z, fixLow t.part z = g z) :
    (OnHosts.inside (closed Λ) (lower p) : Cells Λ T R' β).via r = OnHosts.inside (fixedAt Λ t) (lower (p.via g)) :=
  (congrArg _ (inside_of_lower (closed Λ) p)).trans ((KemCode.via_via ..).trans (Eq.trans (congrArg (Prog.via · p)
    (funext fun z => (call_via ..).trans (e z ▸ h z))) ((inside_of_lower (fixedAt Λ t) _).trans (KemCode.via_via ..)).symm))
theorem Fixes.host (h : Fixes Λ t r) (x s) :
    (OnHosts.inside (closed Λ) ((closed Λ).host x s) : Cells Λ T R' _).via r = OnHosts.inside (fixedAt Λ t) ((fixedAt Λ t).host x s) :=
  h.inside _ fun | .inl _ => rfl | .inr _ => rfl
theorem Fixes.serve (h : Fixes Λ t r) (p : Prog Q₀ R₀ β) (s) :
    (OnHosts.inside (closed Λ) (p.serve (closed Λ).host s) : Cells Λ T R' _).via r =
      OnHosts.inside (fixedAt Λ t) (p.serve (fixedAt Λ t).host s) :=
  (congrArg _ (inside_serve (closed Λ) p s)).trans ((Hop.via_serve ..).trans
    ((congrArg (Prog.serve · p s) (funext₂ h.host)).trans (inside_serve (fixedAt Λ t) p s).symm))
variable {level : ℕ} {start : ι → Cells Λ T R' (Drawn N)} {ora : Drawn N → (y : Ora N T) → Cells Λ T R' y.Reply}
theorem Fixes.atop (h : Fixes Λ t r) (K' : Pairwise.Kem) (x s) : (atopHost K' nb f (closed Λ) S level ora x s).via r =
    atopHost K' nb f (fixedAt Λ t) S level (fun k y => (ora k y).via r) x s := by
  refine (Hop.via_map ..).trans (congrArg _ ((Hop.via_serve ..).trans
    (congrArg (Prog.serve · _ s.2.2) (funext₂ fun y ⟨m, z, v⟩ => ?_))))
  cases y with
  | aim | go => exact (Hop.via_map ..).trans (congrArg _ (h.serve ..))
  | ora => exact (Hop.via_map ..).trans (congrArg _ (h.host ..))
  | svc => exact (Hop.via_map ..).trans (congrArg _ (KemCode.via_via ..))
  | _ => rfl
variable (A : I × Public N → Prog (Up B N ⊕ Site) (Two (Up.Reply B N) Val) α)
theorem Fixes.upon (h : Fixes Λ t r) (hK : K.Plain) (hB : K.Blank) (i : ι) {start' ora'} (es : (start i).via r = start' i)
    (eo : ∀ k y, (ora k y).via r = ora' k y) : (body (KemCode.upon K Λ nb f S level start ora) A i).via r =
    body (OnHosts.atop (K.at t) nb f (fixedAt Λ t) S level start' ora') (fun i => (A i).via (sifted t)) i := by
  refine body_via (sifted t) r ?_ ?_ fun a s => (Hop.via_map ..).trans (congrArg _ (h.inside _ fun | .inl _ => rfl | .inr _ => rfl))
  · exact (Hop.via_bind ..).trans (congrArg₂ _ es (funext fun k => (Hop.via_bind ..).trans
      (congrArg₂ _ (h.inside _ fun | .inl _ => rfl | .inr _ => rfl) rfl)))
  · rintro (x | z) s
    · by_cases fit : Fits x
      swap
      · rw [show sifted t (.inl x) = pure (refused x) from if_neg fit]
        exact congrArg (Prog.via r) (if_neg fit)
      rw [show sifted t (.inl x) = call x from if_pos fit]
      refine (congrArg (Prog.via r) (if_pos fit)).trans ?_
      refine (Hop.via_bind ..).trans ((congrArg (· >>= _) (run_at h.pins (noDraw_met hK x))).trans (Eq.trans ?_ (bind_pure _).symm))
      refine (congrArg _ (congrFun₂ (atop_host _ nb f (closed Λ) S level ora start) x s)).trans ((h.atop ..).trans
        (Eq.trans ?_ (congrFun₂ (atop_host (K.at t) nb f (fixedAt Λ t) S level ora' start') x s).symm))
      cases funext₂ eo
      exact congrArg (fun q => _ <$> (ofCoins q).serve _ s.2.2) (layer_met hB ..)
    · exact (Hop.via_map ..).trans (congrArg _ ((read_via ..).trans (h.pins.read z)))

variable {nb f S} (fr : Frozen) (hK : K.Plain) (hB : K.Blank)
include fr hK hB
theorem keyed_across : (keyed K Λ nb f S).chance A =
    across fun t => (OnHosts.keyed N (K.at t) nb f (fixedAt Λ t) S).chance fun i => (A i).via (sifted t) :=
  (odds_across fr _ _ (body (keyed K Λ nb f S) A ())).trans (congrArg across (funext fun t => congrArg odds (congrArg _
    ((fixes_mid Λ t).upon nb f S A hK hB () (hosts_at hK fun s => (read_via ..).trans ((fixes_mid Λ t).pins.read s)) fun k y => by
      cases y
      · exact run_at (fixes_mid Λ t).pins (hK.2.2 ..)
      all_goals rfl))))
theorem table_across (Γ : Game Unit _ Bool) : Γ.chance ((toTable K Λ nb f S).run A) =
    across fun t => Γ.chance ((OnHosts.toTable N (K.at t) nb f (fixedAt Λ t) S).run fun i => (A i).via (sifted t)) :=
  (chance_across fr _ _ Γ (body (toTable K Λ nb f S) A)).trans (congrArg across (funext fun t => congrArg Γ.chance (funext fun i =>
    congrArg _ ((fixes_mid Λ t).upon nb f S A hK hB i (hosts_at hK fun s => (read_via ..).trans ((fixes_mid Λ t).pins.read s)) fun k y => by
      cases y
      · exact run_at (fixes_mid Λ t).pins (hK.2.2 ..)
      all_goals rfl))))
theorem pair_across (Γ : Game Unit _ Bool) : Γ.chance ((toPair K Λ nb f S).run A) =
    across fun t => Γ.chance ((OnHosts.toPair N (K.at t) nb f (fixedAt Λ t) S).run fun i => (A i).via (sifted t)) :=
  (chance_across fr _ _ Γ (body (toPair K Λ nb f S) A)).trans (congrArg across (funext fun t => congrArg Γ.chance (funext fun i =>
    congrArg _ ((fixes_mid Λ t).upon nb f S A hK hB i (hosts_at hK fun s => (read_via ..).trans ((fixes_mid Λ t).pins.read s)) fun k y => by
      cases y
      · exact run_at (fixes_mid Λ t).pins (hK.2.2 ..)
      all_goals rfl))))
end MoulinUnaided.Whole.Pairwise.OnHosts.KemCode
