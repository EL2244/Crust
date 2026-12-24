import MoulinUnaided.Proof.Shared.NumberTop
import MoulinUnaided.Proof.Whole.Channels.LateMarkCountKeyed
import MoulinUnaided.Proof.Whole.Channels.LateMarkCountLayer
import MoulinUnaided.Proof.Whole.Committees.KeyRows
import MoulinUnaided.Proof.Whole.Committees.Mark
open _root_.Common Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.OnHosts
open Classical
open _root_.Common (Nothing)
variable {G : Setup} {α ι Q' : Type} {R' : Q' → Type} {n : ℕ}
variable {T : Kinds} {I Q₀ : Type} {R₀ : Q₀ → Type} {N : Hosts G} {B : Net G T I R₀} {K : Kem} {nb : ℕ} {f : Public N → Prf G T}
def going (a : ℕ) : Low B N → ℕ | .go .. => a | _ => 0
theorem wt_once {text pk tab} (x : Up B N) (hx : ¬ x.isOra) (u : Notes N T) : Wt (going n) (layer K nb text pk tab x u) n := by
  cases x with
  | go x e =>
    refine Wt.then (n := 0) (m := n) (.call le_rfl) (fun b => ?_) (by omega)
    rcases b with _ | b
    · exact .map _ (.call le_rfl)
    · dsimp only
      split_ifs with h
      · exact .pure _
      exact ((wt_moves (a := n) (s := 0) (k := 256) _ _ _ _ (by omega)).less fun y => by cases y <;> simp [going, heft]).mono (by simp)
  | ora => exact absurd rfl hx
  | outside => exact .ite (.map _ (.call (Nat.zero_le _))) (.pure _)
  | aside => exact .ite (Wt.then (n := 0) (m := 0) (.call le_rfl) (fun _ => .map _ (.call le_rfl)) (Nat.zero_le _)) (.pure _)
  | _ => exact .map _ (.call (Nat.zero_le _))
variable {Λ : Layer I R₀ α (Public N) Nothing Bool} {S : Sight B Λ.σ} {level : ℕ} {start : ι → Above Λ T R' (Drawn N)}
  {ora : Drawn N → (y : Ora N T) → Above Λ T R' y.Reply}
theorem atop_once {c : Q' ⊕ Λ.Z ⊕ Ora N T → Bool} {c₀ : Empty ⊕ Λ.Z → Bool} (hc : ∀ z, c (.inr (.inl z)) = c₀ (.inr z))
    {Inv : Λ.σ → Prop} {w : Q₀ → ℕ} (hh : ∀ x z, Inv z → Law.Spends c₀ (Λ.host x z) (w x) fun r _ => Inv r.2)
    (ha : ∀ x u, Wt w (B.aim x u) 0) (hg : ∀ x u y, Wt w (B.go x y u) n)
    (hr : ∀ x t j π r z, Inv z → Inv (S.refit x t j π (r, z)).2) (ho : ∀ k y, Law.Calls c (ora k y) 0)
    (x : Up B N) (hx : ¬ x.isOra) (t) (ht : Inv t.2.2.2.1) :
    Law.Spends c ((atop K nb f Λ S level start ora).host x t) n fun r _ => Inv r.2.2.2.2.1 := by
  have hh' (x z) (hz : Inv z) : Law.Spends c₀ (Λ.host x z) (w x) fun r _ => Inv r.2 ∧ 0 ≤ 0 + 0 :=
    (hh x z hz).imp fun _ _ e => ⟨e, le_rfl⟩
  rw [atop_host]
  refine Law.spends_map.2 ((serve_wt (I := fun z : B.μ × Λ.σ × Vault N T => Inv z.2.1) (φ := fun _ => 0)
    (w := fun y : Low B N => going n y + match y with | .ora x => w x | _ => 0) (v := fun _ => 0) (fun y ⟨u, z, k⟩ hz => ?_)
    (wt_quiet (wt_once x hx _) (quiet_layer x hx _)) (wt_zero _) ht).imp fun _ _ e => e.1)
  cases y with
  | aim y => exact Law.spends_map.2 (spends_inside hc (serve_wt (φ := fun _ => 0) hh' (ha y u) (wt_zero _) hz))
  | go y b => exact Law.spends_map.2 (spends_inside hc (serve_wt (φ := fun _ => 0) hh' (hg y u b) (wt_zero _) hz))
  | ora y => exact Law.spends_map.2 (spends_inside hc (by simpa [going] using hh y z hz))
  | logged | sealed => exact ⟨hz, le_rfl⟩
  | refit => exact ⟨hr _ _ _ _ _ z hz, le_rfl⟩
  | svc y => exact Law.spends_map.2 ((via_wt (ho _) (wt_zero _)).imp fun _ _ _ => ⟨hz, le_rfl⟩)
end MoulinUnaided.Whole.Pairwise.OnHosts

namespace MoulinUnaided.Whole.Committees.Mark
open Classical Finset Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join MoulinUnaided.Whole.Draws
open Moulin.Engine (Top Move World advance)
open Moulin.Engine.Pace
open Moulin.Proof.Mark (plain apart coined enter keyedCall plain_none under_one coined_spends tosses draws_tosses)
open MoulinUnaided.Whole.Parts.Mark (Face around)
open Common.Hop (calls_add calls_le)
open Moulin.Proof.Box (Ora X)
variable {G : Box.Setup} {α β γ ι Z : Type} {V : Z → Type} {n m : ℕ}

theorem apart_calls (p : PMF β) : ∀ n (c : Fin n → Option ι), Law.Calls keyedCall (apart (V := V) n c p) (∑ i, (c i).isSome.toNat)
  | 0, _ => fun _ _ => trivial
  | n + 1, c => by
    refine calls_le (n := (c 0).isSome.toNat) ?_ (fun _ => calls_add (m := 0) (apart_calls p n _) fun _ => trivial)
      (by rw [Fin.sum_univ_succ]; omega)
    cases c 0
    exacts [fun _ _ => trivial, under_one ..]
theorem apart_least (p : PMF β) : ∀ n (c : Fin n → Option ι) (f : (Fin n → β) → Draws.Keyed ι Unit V γ),
    ∀ d < ∑ i, (c i).isSome.toNat, ¬ Law.Calls keyedCall (apart n c p >>= f) d
  | 0, _, _, _, l => absurd l (Nat.not_lt_zero _)
  | n + 1, c, f, d, l => by
    rw [Fin.sum_univ_succ] at l
    rw [apart, LawfulMonad.bind_assoc]
    cases e : c 0 with
    | none =>
      obtain ⟨a, ha⟩ := p.support_nonempty
      intro u
      have v : Law.Calls keyedCall ((apart n (fun i => c i.succ) p >>= fun b => pure (Fin.cons a b)) >>= f) d := u a ha
      rw [LawfulMonad.bind_assoc] at v
      exact apart_least p n _ _ _ (by simpa [e] using l) v
    | some x =>
      intro u
      have v : Law.Calls keyedCall ((apart n (fun i => c i.succ) p >>= fun b => pure (Fin.cons (Draws.value p 0) b)) >>= f) (d - 1) :=
        u.2 (0 : ℕ)
      rw [LawfulMonad.bind_assoc] at v
      exact apart_least p n _ _ _ (by have : 1 ≤ d := u.1; simp only [e, Option.isSome_some, Bool.toNat_true] at l; omega) v
theorem card_sum (P : Finset (Box.Party G)) : #P = ∑ j, if j ∈ P then 1 else 0 := by simp
theorem members_le (c : Box.Party G → Option ι) (v) (e : Entered G) : ∑ j, (members c (.enter v e) j).isSome.toNat ≤ #e.t.old :=
  (sum_le_sum fun j _ => by simp only [members]; split_ifs; exacts [Bool.toNat_le _, le_rfl]).trans (card_sum _).ge
theorem members_eq {c : Box.Party G → Option ι} (v) {e : Entered G} (h : ∀ j ∈ e.t.old, (c j).isSome) :
    #e.t.old = ∑ j, (members c (.enter v e) j).isSome.toNat :=
  (card_sum _).trans (sum_congr rfl fun j _ => by simp only [members]; split_ifs with hj; exacts [by rw [h j hj]; rfl, rfl])
theorem enter_calls {c : Box.Party G → Option ι} (rid) {e : Entered G} (s) (h : ∑ j, (c j).isSome.toNat ≤ #e.t.old) :
    Law.Calls keyedCall (Moulin.Proof.Mark.enter c rid e s) 128 := by
  unfold Moulin.Proof.Mark.enter
  split
  · next P home no K hk =>
    split_ifs with t
    swap; · trivial
    have le : #e.t.old ≤ 128 := by
      simp only [Takes, hk] at t
      rw [Task.old, hk]
      exact t.2.2.2.1.trans (by cases G.cls home <;> simp [most])
    exact calls_le (m := 0 + (128 + 0)) (plain_none _) (fun _ => calls_add (Hop.calls_sample _) fun ⟨_, _⟩ =>
      calls_add (Law.calls_mono (apart_calls ..) (h.trans le)) fun _ => trivial) (by omega)
  · exact Law.calls_mono (plain_none _) (Nat.zero_le _)

variable (last : α → State G → X Bool)
theorem around_calls (c : Option ι) (c' : Box.Party G → Option ι) (x z) :
    Law.Calls keyedCall (Parts.Mark.around last c (members c' x) x z) (price 128 x) := by
  cases x with
  | base x => exact plain_none _
  | draw exact l => exact Law.calls_map.2 (under_one ..)
  | enter v e =>
    exact calls_add (m := 0) (enter_calls (e := { e with t := e.t.back }) _ _
      ((members_le c' v e).trans_eq (congrArg card e.t.back_old.symm))) fun _ => Law.calls_map.2 (plain_none _)
theorem draws_keyed (c : ι) (c' e) {p : PartyProg (eng G) β} (h : Pace.Draws p n) (f : _ → Coin.Prog _ _ γ) (z) (l : m < n) :
    ¬ Law.Calls keyedCall (coined (some c) (fun x => Parts.Mark.around last (some c) (members c' x) x) (advance (F := Parts.Mark.Face G) e p >>= f) z) m := by
  induction p generalizing n m with
  | ret a => exact absurd (show n = 0 from h) (by omega)
  | coin j g ih => exact fun u => ih (m := m - 1) _ (h.2 _) (by have : 1 ≤ m := u.1; omega) (u.2 (0 : ℕ))
  | ask x g ih =>
    cases x with
    | draw _ => exact fun u => ih (m := m - 1) _ (h.2 _) (by have : 1 ≤ m := u.1; omega) (u.2 (0 : ℕ))
    | send _ => exact h.elim

end MoulinUnaided.Whole.Committees.Mark
