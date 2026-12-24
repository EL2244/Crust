import MoulinUnaided.Proof.Whole.Committees.KemRowsCount
import MoulinUnaided.Proof.Whole.Committees.KeyRows
import MoulinUnaided.Proof.Whole.Kem.Rows
open Common Common.Hop
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.OnHosts.KemCode.Owes
open Classical Finset Function
open Common (Layer)
open Common.Hop (Weigh lower)
open MoulinUnaided.Whole.Pairwise.KemCode (weigh_map)
open MoulinUnaided.Whole.Pairwise.OnHosts.KemCode.Rows (opens heavy wt_fits wt_store)
variable {G : Moulin.Engine.Setup} {T : Kinds} {α β γ ι D I Q Q₀ Q' : Type} {R₀ : Q₀ → Type} {R' : Q' → Type} {N : Hosts G}
  {B : Net G T I R₀} {k n : ℕ}

theorem atop_fits {K : Pairwise.Kem} {nb : ℕ} {f : Public N → Prf G T} {s : ℕ} {Λ : Layer I R₀ α (Public N) Nothing Bool} {S : Sight B Λ.σ} {level : ℕ} {start : ι → Above Λ T R' (Drawn N)}
    {ora : Drawn N → (y : Ora N T) → Above Λ T R' y.Reply}
    {c : Q' ⊕ Λ.Z ⊕ Ora N T → Bool} {c₀ : Empty ⊕ Λ.Z → Bool} (hc : ∀ z, c (.inr (.inl z)) = c₀ (.inr z))
    {Inv : Λ.σ → Prop} {φ : Λ.σ → ℕ} {w v : Q₀ → ℕ} {t e : ℕ}
    (hh : ∀ x z, Inv z → Law.Spends c₀ (Λ.host x z) (w x) fun r _ => Inv r.2 ∧ φ r.2 ≤ φ z + v x)
    (hw : ∀ x u y, Wt w (B.aim x u) n ∧ Wt w (B.go x y u) n) (hv : ∀ x u y, Wt v (B.aim x u) e ∧ Wt v (B.go x y u) e)
    (hr : ∀ x t j π r z, Inv z → Inv (S.refit x t j π (r, z)).2 ∧ φ (S.refit x t j π (r, z)).2 ≤ φ z)
    (ho : ∀ k y, Law.Calls c (ora k y) (s + t * opens y)) (x : Up B N) (hx : ¬ x.isOra) (fit : Fits x) (z) (hz : Inv z.2.2.2.1) :
    Law.Spends c ((atop K nb f Λ S level start ora).host x z) (2 * n + s * most true + t * 255)
      fun r _ => Inv r.2.2.2.2.1 ∧ φ r.2.2.2.2.1 ≤ φ z.2.2.2.1 + 2 * e := by
  rw [atop_host]
  refine Law.spends_map.2 (serve_wt (I := fun z : B.μ × Λ.σ × Vault N T => Inv z.2.1) (φ := fun z => φ z.2.1)
    (v := fun y : Low B N => heft e 0 y + match y with | .ora x => v x | _ => 0) (fun y ⟨u, z, k⟩ hz => ?_)
    (wt_fits (v := w) x hx fit _) ((wt_quiet (wt_layer x hx _) (quiet_layer x hx _)).mono (by simp)) hz)
  cases y with
  | aim y => exact Law.spends_map.2 (spends_inside hc (serve_wt hh (hw y u 0).1 (hv y u 0).1 hz))
  | go y b => exact Law.spends_map.2 (spends_inside hc (serve_wt hh (hw y u b).2 (hv y u b).2 hz))
  | ora y => exact Law.spends_map.2 (spends_inside hc (by simpa [heft, heavy] using hh y z hz))
  | logged | sealed => exact ⟨hz, Nat.le_add_right ..⟩
  | refit => exact (hr _ _ _ _ _ z hz).imp_right fun h => h.trans (Nat.le_add_right ..)
  | svc y => exact Law.spends_map.2 ((via_wt (ho _) (wt_store ..)).imp fun _ _ _ => ⟨hz, Nat.le_add_right ..⟩)

variable {Λ : Layer I R₀ α (Public N) Ans Bool}
def inner (q : Prog (Hash ⊕ Λ.Z) (Two Ans Λ.V) β) : Cells Λ T R' β := q.via fun z => call (Sum.inr (Sum.inl z))
theorem inside_lower (q : Prog (Hash ⊕ Λ.Z) (Two Ans Λ.V) β) :
    (inside (closed Λ) (lower q) : Cells Λ T R' β) = inner q := congrArg _ (raise_lower q)
theorem weigh_inner {o' : Q' → Bool} {q : Prog (Hash ⊕ Λ.Z) (Two Ans Λ.V) β} (h : Weigh (fun _ => true) 1 q n) :
    Weigh o' k (inner q : Cells Λ T R' β) n := by
  induction q generalizing n with
  | ret => trivial
  | draw p g ih => exact h
  | ask y g ih =>
    rcases y with z | z
    exacts [⟨h.2.1, fun r => ih r (h.2.2 r)⟩, ⟨h.1, fun r => ih r (h.2 r)⟩]
theorem weigh_forward {q : Prog (Hash ⊕ Λ.Z) (Two Ans Λ.V) β} (h : Weigh (fun _ => true) k q n) :
    Weigh Sum.isRight k (forward (T := T) Λ (inner q)) n := by
  induction q generalizing n with
  | ret => trivial
  | draw p g ih => exact h
  | ask y g ih =>
    rcases y with z | z
    exacts [⟨rfl, h.2.1, fun r => ih r (h.2.2 r)⟩, ⟨h.1, fun r => ih r (h.2 r)⟩]
theorem forward_map (g : β → γ) (p : Cells Λ T Asked β) : forward Λ (g <$> p) = g <$> forward Λ p := Hop.via_map _ p g
theorem spends_forward {m : (Bytes ⊕ Hash) ⊕ (Hash ⊕ Λ.Z) ⊕ Ora N T → Bool} (hm : ∀ z, m (.inl (.inr z)) = m (.inr (.inl (.inl z))))
    {P : β → ℕ → Prop} {p : Cells Λ T Asked β} (h : Law.Spends m p n P) : Law.Spends m (forward Λ p) n P := by
  induction p generalizing n with
  | ret => exact h
  | draw q g ih => exact fun b hb => ih b (h b hb)
  | ask y g ih =>
    rcases y with y | (z | z) | y
    exacts [⟨h.1, fun r => ih r (h.2 r)⟩, ⟨hm z ▸ h.1, fun r => ih r (hm z ▸ h.2 r)⟩, ⟨h.1, fun r => ih r (h.2 r)⟩,
      ⟨h.1, fun r => ih r (h.2 r)⟩]
theorem calls_cell {m : Q' ⊕ (Hash ⊕ Λ.Z) ⊕ Ora N T → Bool} (hm : ∀ z, (m (.inr (.inl (.inl z)))).toNat ≤ k) (s : Site) :
    Law.Calls m (read (cell Λ) s : Cells Λ T R' _) k := by
  rcases s with x | p <;> exact ⟨hm _, fun _ => trivial⟩
variable {K : Kem} {nb : ℕ} {f : Public N → Prf G T} {S : Sight B Λ.σ} {level : ℕ} {start : ι → Cells Λ T R' (Drawn N)}
  {ora : Drawn N → (y : Ora N T) → Cells Λ T R' y.Reply}
def answer (B : Net G T I R₀) (ans : (x : Q₀) → Prog (Hash ⊕ Λ.Z) (Two Ans Λ.V) (R₀ x)) :
    (x : Up B N ⊕ Site) → Cells Λ T R' (Two (Up.Reply B N) Val x)
  | .inl (.ora y) => if B.free y then (fun v : R₀ y => some v) <$> inner (ans y) else pure none
  | .inl (.go ..) | .inl (.key ..) | .inl (.aside ..) => pure none | .inl (.outside ..) => pure 0 | .inl (.seat _) => pure ()
  | .inr z => read (cell Λ) z
variable {data : Λ.σ → D} {ans : D → (x : Q₀) → Prog (Hash ⊕ Λ.Z) (Two Ans Λ.V) (R₀ x)} {w : ℕ → ℕ}
  (r : Λ.Reads B.free (fun _ => true) data ans w)
include r
theorem upon_call (t : Drawn N × Notes N T × B.μ × Λ.σ × Vault N T) (x) (hx : marks Up.isOra x) :
    (upon K Λ nb f S level start ora).host x t = (·, t) <$> answer B (ans (data t.2.2.2.1)) x := by
  rcases x with (_ | _ | _ | y | _ | _) | z <;> try cases hx
  · refine (if_pos trivial).trans ?_
    refine (atop_ora (K := K.checks) (Λ := closed Λ) (start := start) (p := lower (ans (data t.2.2.2.1) y)) fun hf =>
      (congrArg lower (r.host _ y hf)).trans (Hop.via_map ..)).trans ?_
    rw [inside_lower]; rfl
  · rfl
theorem upon_reads (o' : Q' → Bool) : (upon K Λ nb f S level start ora).Reads (marks Up.isOra) o' (fun t => data t.2.2.2.1)
    (fun d => answer B (ans d)) fun _ => max (w 1) 1 := by
  refine ⟨upon_call r, fun d x j hx => ?_⟩
  rcases x with (_ | _ | _ | y | _ | _) | (z | z) <;> try cases hx
  · dsimp only [answer]
    split_ifs with hf
    exacts [KemCode.weigh_map _ (weigh_mono (weigh_inner (r.weigh d y 1 hf)) (le_max_left ..)), trivial]
  all_goals exact ⟨le_max_right .., fun _ => trivial⟩
theorem toKem_reads (s : Slot N) : (toKem K Λ nb f S s).Reads (marks Up.isOra) Sum.isRight (fun t => data t.2.2.2.1)
    (fun d x => forward Λ (answer B (ans d) x)) fun j => max (w j) j := by
  refine ⟨fun t x hx => (congrArg (forward Λ) (upon_call r t x hx)).trans (forward_map ..), fun d x j hx => ?_⟩
  rcases x with (_ | _ | _ | y | _ | _) | (z | z) <;> try cases hx
  · dsimp only [answer]
    split_ifs with hf
    · rw [forward_map]; exact KemCode.weigh_map _ (weigh_mono (weigh_forward (r.weigh d y j hf)) (le_max_left ..))
    · trivial
  all_goals exact ⟨rfl, le_max_right .., fun _ => trivial⟩
end MoulinUnaided.Whole.Pairwise.OnHosts.KemCode.Owes
