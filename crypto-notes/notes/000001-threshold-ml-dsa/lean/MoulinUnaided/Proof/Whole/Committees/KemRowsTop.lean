import MoulinUnaided.Proof.Whole.Channels.KeyRows
import MoulinUnaided.Proof.Whole.Committees.KemRowsCount
import MoulinUnaided.Proof.Whole.Kem.Rows
open Common
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.OnHosts.KemCode
open Classical Finset Function
open Common (ofCoins)
open Common (Layer onBelow)
open Common.Hop (spends_mono)
open Common.Hop (calls_add)
open MoulinUnaided.Whole.Pairwise.KemCode (calls_all calls_code calls_dec)
namespace Rows
variable {G : Moulin.Engine.Setup} {T : Kinds} {α β I Q Q₀ : Type} {R : Q → Type} {R₀ : Q₀ → Type} {N : Hosts G} {B : Net G T I R₀} {K : Kem}
  {nb : ℕ} {f : Public N → Prf G T} {c a m : ℕ}

section
variable {k : ℕ} (hc : K.Costs c)
include hc
theorem calls_made (fix w) (m : Slot N → Block) :
    Law.Calls (fun _ => true) (made K fix w m) (c * (N.count + Fintype.card (Slot N))) :=
  Law.calls_mono (calls_add (calls_all fun _ => hc.1 _) fun _ =>
    calls_add (m := 0) (calls_all fun _ => hc.2.1 _ _) fun _ => trivial) (by rw [Fintype.card_fin]; exact le_of_eq (by ring))
theorem calls_hosts {m : Q → Bool} {h : (s : Site) → Prog Q R (Val s)} (hh : ∀ s, Law.Calls m (h s) k) :
    Law.Calls m (hosts (N := N) K h) (k * (c * (N.count + Fintype.card (Slot N)))) := fun _ _ => calls_code hh (calls_made hc ..)
theorem calls_met (x : Up B N) (fit : Fits x) : Law.Calls (fun _ => true) (met K x) (c * 255) := by
  rcases x with ⟨x, e⟩ | _ | _ | _ | _ | _ <;> try trivial
  refine Law.calls_mono (Law.calls_map.2 (calls_all fun _ => hc.2.1 _ _)) ?_
  rw [mul_comm, Fintype.card_coe]
  exact Nat.mul_le_mul_left c ((card_le_card (filter_subset_filter _ (subset_univ _))).trans fit.1)
end

theorem plain_reads : (plain (α := α) K nb f B).Reads (marks Up.isOra) (marks B.free) (fun _ => ()) (fun _ => fun
    | .inl (.ora x) => if B.free x then (fun r : R₀ x => some r) <$> call (Sum.inl (Sum.inl x)) else pure none
    | .inl (.go ..) | .inl (.key ..) | .inl (.aside ..) => pure none | .inl (.outside ..) => pure 0 | .inl (.seat _) => pure ()
    | .inr z => call (Sum.inl (Sum.inr z))) id := by
  refine ⟨fun s x hx => ?_, fun t x j hx => ?_⟩ <;> rcases x with (_ | _ | _ | x | _ | _) | z <;> try cases hx
  · refine (if_neg (not_not.2 trivial)).trans ?_
    show (fun r : (_ × Notes N T) × B.μ × Vault N T => (r.1.1, s.1, r.1.2, r.2)) <$> (ofCoins (layer K.checks _ _ _ _ _ _)).serve _ _ = _
    simp only [layer]; split_ifs <;> rfl
  · rfl
  · dsimp only; split_ifs with h
    exacts [⟨h, le_rfl, fun _ => trivial⟩, trivial]
  · exact ⟨rfl, le_rfl, fun _ => trivial⟩
variable (hc : K.Costs c) {d : (Q₀ ⊕ Site) ⊕ Ora N T → Bool} {k w s : ℕ} (hk : ∀ z, (d (.inl (.inr z))).toNat ≤ k)
include hc hk
theorem plain_message (hB : K.Blank) (hs : ∀ y, (d (.inr y)).toNat ≤ s)
    (hw : ∀ x u v, Wt (fun y => (d (.inl (.inl y))).toNat) (B.aim x u) w ∧ Wt (fun y => (d (.inl (.inl y))).toNat) (B.go x v u) w)
    (x) (hx : ¬ marks Up.isOra x) (t) :
    Law.Spends d ((plain (α := α) K nb f B).host x t) (2 * w + s * 1024 + k * (510 * c)) fun _ _ => True := by
  rcases x with x | z
  swap
  · exact absurd rfl hx
  by_cases fit : Fits x
  swap
  · exact (show (plain (α := α) K nb f B).host (.inl x) t = pure (refused x, t) from if_pos fit) ▸ trivial
  have code {γ : Type} {p : Code γ} {n} (h : Law.Calls (fun _ => true) p n) : Law.Calls d
      (p.via fun z => (call (Sum.inl (Sum.inr z)) : Prog _ (Two (Two R₀ Val) Ora.Reply) _)) (k * n) :=
    calls_code (by exact fun z => ⟨hk z, fun _ => trivial⟩) h
  have net {γ : Type} {p : Coin.Prog Q₀ R₀ γ} (h : Wt (fun y => (d (.inl (.inl y))).toNat) p w) : Law.Spends d
      ((ofCoins p).via fun y => (call (Sum.inl (Sum.inl y)) : Prog _ (Two (Two R₀ Val) Ora.Reply) _)) w
      fun _ _ => True := via_wt (by exact fun y => ⟨le_rfl, fun _ => trivial⟩) h
  refine (congrArg (Law.Spends d · _ _) (if_neg (not_not.2 fit))).mpr ?_
  refine Law.spends_bind.2 (Law.spends_of_calls (code (calls_met hc x fit)) (by nlinarith) fun K' j l => ?_)
  refine spends_mono (n := 2 * w + s * most false + k * c * 255) (Law.spends_map.2 ((serve_wt (I := fun _ => True)
    (φ := fun _ => 0) (v := heft 0 0) (fun y z _ => ?_) (wt_fits (v := fun _ => 1) x hx fit _)
    (wt_layer x hx _) trivial).imp fun _ _ _ => trivial)) (le_trans (Nat.le_sub_of_add_le (by
      rw [most_false]; nlinarith)) l)
  cases y with
  | aim y => exact Law.spends_map.2 ((net (hw y _ 0).1).imp fun _ _ _ => ⟨trivial, Nat.zero_le _⟩)
  | go y v => exact Law.spends_map.2 ((net (hw y _ v).2).imp fun _ _ _ => ⟨trivial, Nat.zero_le _⟩)
  | ora y => exact ⟨(Bool.toNat_le _).trans (Nat.le_add_left ..), fun _ => ⟨trivial, Nat.zero_le _⟩⟩
  | logged | sealed | refit => exact ⟨trivial, Nat.zero_le _⟩
  | svc y =>
    refine Law.spends_map.2 ((via_wt (fun y => ?_) (wt_store ..)).imp fun _ _ _ => ⟨trivial, Nat.zero_le _⟩)
    cases y
    exacts [Law.calls_mono (code (calls_dec hc hB _ _)) ((mul_assoc ..).ge.trans (Nat.le_add_left ..)),
      ⟨(hs _).trans (Nat.le_add_right ..), fun _ => trivial⟩, ⟨(hs _).trans (Nat.le_add_right ..), fun _ => trivial⟩]
omit hk
variable (hB : K.Blank) (h : B.Costs a m)
include hB h
theorem plain_steps : (plain (α := α) K nb f B).Steps (marks Up.isOra) (Sum.elim (marks B.free) fun _ => true) (fun _ => True)
    (2 * a + 1024 + 510 * c) :=
  ⟨fun _ => trivial,
    fun x t hx _ => spends_mono (plain_message (k := 1) (s := 1) hc (fun _ => le_rfl) hB (fun _ => le_rfl)
      (fun x u v => ⟨wt_of_calls (h x u).1, wt_of_calls ((h x u).2.2 v).1⟩) x hx t) (by nlinarith), fun _ _ _ => trivial⟩
theorem plain_sends : (plain (α := α) K nb f B).Steps (marks Up.isOra) (onBelow (!marks B.free ·)) (fun _ => True) (2 * m) :=
  ⟨fun _ => trivial,
    fun x t hx _ => spends_mono (plain_message (k := 0) (s := 0) hc (fun _ => le_rfl) hB (fun _ => le_rfl)
      (fun x u v => ⟨wt_of_calls (h x u).2.1, wt_of_calls ((h x u).2.2 v).2⟩) x hx t) (by omega), fun _ _ _ => trivial⟩

end Rows
theorem passing : Passing := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc hB h => ⟨⟨_, Rows.plain_reads⟩, Rows.plain_steps hc hB h,
  Rows.plain_sends hc hB h, Law.calls_mono (Rows.calls_hosts (k := 1) hc fun _ => ⟨le_rfl, fun _ => trivial⟩) (one_mul _).le⟩
end MoulinUnaided.Whole.Pairwise.OnHosts.KemCode
