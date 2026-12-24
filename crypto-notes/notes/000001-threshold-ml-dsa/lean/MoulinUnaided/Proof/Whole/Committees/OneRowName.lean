import MoulinUnaided.Proof.Whole.Committees.KeyBridgeBase
import MoulinUnaided.Proof.Whole.Committees.WideNameLayer
import MoulinUnaided.Whole.Pairwise.KemHosts
open _root_.Common Common.Hop Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.OnHosts.KemCode.Owes
namespace Naming
open Classical Finset
open _root_.Common (ofCoins Leaves)
open _root_.Common (Layer Nothing)
open Moulin.Proof.Late (Tracks)
open MoulinUnaided.Whole.Pairwise.Pads (Makes)
variable {G : Setup} {T : Kinds} {α β γ I Q₀ Q : Type} {R₀ : Q₀ → Type} {N : Hosts G} {B : Net G T I R₀} {K : Pairwise.Kem}
  {nb : ℕ} {f : Public N → Prf G T} {Λ : Layer I R₀ α (Public N) Nothing Bool} {S : Sight B Λ.σ} {tab : Slot N → Bytes}
  {pk : Host N → Bytes} {ora : Drawn N → (y : Ora N T) → Above Λ T (Paired N T) y.Reply}
def Quiet (ora : Drawn N → (y : Ora N T) → Above Λ T (Paired N T) y.Reply) : Prop :=
  (∀ k a c s, Tracks (ora k (.dec a c)) s fun _ s' => s' = s) ∧ (∀ k t x s, Tracks (ora k (.table t x)) s fun _ s' => s' = s) ∧
    ∀ k n x, ora k (.named n x) = Common.call (Sum.inl (n, k.pk, x))
variable (ho : Quiet ora)
include ho
attribute [local irreducible] opened in
theorem tracks_vault (g : Prf G T) (k : Drawn N) (y : Svc N T) (v : Vault N T) {s} (h : s ⊆ v.named) :
    Tracks ((ofCoins (vault g 2 tab y v)).via (ora k)) s
      fun r s' => s' ⊆ r.2.named ∧ #r.2.named ≤ #v.named + pairing (B := B) (.svc y) := by
  have op (a c x) : Tracks ((ofCoins (opened g 2 tab a c x)).via (ora k)) s fun _ s' => s' = s := by
    unfold opened; split_ifs
    · exact (ho.2.1 k _ x s).bind fun _ _ e => e
    · erw [ofCoins_map, Hop.via_map]; exact Tracks.bind (P := fun _ s' => s' = s) ((ho.1 k a c s).bind fun _ _ e => e) fun _ _ e => e
  have va (j x) : Tracks ((ofCoins (v.value g j x)).via (ora k)) s fun _ s' => s' ⊆ v.named := by
    unfold Vault.value
    cases e : v.key j
    · exact h
    · show Tracks (Prog.bind (ora k (.named _ x)) _) _ _
      rw [ho.2.2]; exact fun _ => insert_subset (key_named e) h
  have on {β γ : Type} {p : Asking N T β} {P P'} (g : β → γ) (u : Tracks ((ofCoins p).via (ora k)) s P)
      (w : ∀ b s, P b s → P' (g b) s) : Tracks ((ofCoins (p >>= fun b => pure (g b))).via (ora k)) s P' := by
    erw [ofCoins_bind, Hop.via_bind]; exact u.bind w
  have none (b : Block) (n : ℕ) : s ⊆ (v.add true (.inl b)).2.named ∧ #(v.add true (.inl b)).2.named ≤ #v.named + n := by
    rw [named_add]; exact ⟨h.trans subset_union_left, by simp⟩
  cases y with
  | pair t l c =>
    simp only [vault]
    split
    · split_ifs with a b
      · exact none ..
      · refine ⟨h.trans (by rw [named_add]; exact subset_union_left), ?_⟩
        rw [named_add]; exact (card_union_le ..).trans (by simp [pairing])
      · exact absurd le_rfl b
    · exact none ..
  | pairC j i o l c =>
    simp only [vault]
    split
    · next b _ =>
      exact on (P' := fun (r : _ × Vault N T) s' => s' ⊆ r.2.named ∧ #r.2.named ≤ #v.named + 0)
        (fun y : Block => v.add true (.inl (g o.2 (.pair j i l (ctx j i o.1 c)) + y))) (op b c (.pair i j l (ctx j i o.1 c)))
        fun _ _ e => e ▸ none ..
    · exact none ..
  | outside a c y => exact on _ (op ..) fun _ _ e => ⟨e ▸ h, le_rfl⟩
  | eval j x =>
    refine on (P' := fun (r : _ × Vault N T) s' => s' ⊆ r.2.named ∧ #r.2.named ≤ #v.named + 0) _ (va ..) fun _ _ e => ?_
    dsimp only; split <;> exact ⟨e, le_rfl⟩
  | test j e t => simp only [vault]; split_ifs; exacts [⟨h, le_rfl⟩, on _ (va ..) fun _ _ e => ⟨e, le_rfl⟩]
  | _ => exact ⟨h, le_rfl⟩

variable {began : Λ.σ → ℕ → Prop} (hB : Begins B S began) (k : Drawn N)
variable (ora) in
abbrev Served (p : Lay B N β) (w : St B Λ) := (ofCoins p).serve (inner f Λ S 2 ora k) w
include hB
theorem inner_moves (y : Low B N) (w : St B Λ) {s} (h : s ⊆ w.2.2.named) :
    Tracks (inner f Λ S 2 ora k y w) s fun r => Moved began w (pairing y) r.2 := by
  obtain ⟨m, z, v⟩ := w
  cases y with
  | aim x => exact (tracks_inside (leaves_below hB _ z) s).bind fun _ _ e => ⟨e.2 ▸ h, le_rfl, e.1⟩
  | go x u => exact (tracks_inside (leaves_below hB _ z) s).bind fun _ _ e => ⟨e.2 ▸ h, le_rfl, e.1⟩
  | ora x => exact (tracks_inside (hB.host x z) s).bind fun _ _ e => ⟨e.2 ▸ h, le_rfl, e.1⟩
  | refit => exact ⟨h, le_rfl, fun _ => hB.refit _ _ _ _ _ _ _⟩
  | svc y => exact (tracks_vault (B := B) ho _ k y v h).bind fun _ _ e => ⟨e.1, e.2, fun _ => id⟩
  | _ => exact ⟨h, le_rfl, fun _ => id⟩
theorem served_moves {p : Lay B N β} {P : β → Prop} {n} (u : Wt pairing p n) (e : Ends P p) (w : St B Λ) {s} (h : s ⊆ w.2.2.named) :
    Tracks (Served (f := f) (S := S) ora k p w) s fun r s => P r.1 ∧ Moved began w n r.2 s := by
  induction p generalizing n w s with
  | ret b => exact ⟨e, h, Nat.le_add_right .., fun _ => id⟩
  | coin j g ih => exact fun i _ => ih i (u i) (e i) w h
  | ask y g ih =>
    exact (inner_moves ho hB k y w h).bind fun r s' a => (ih r.1 (u.2 r.1) (e r.1) r.2 a.1).imp fun x _ b =>
      ⟨b.1, b.2.1, by have := u.1; have := a.2.1; have := b.2.2.1; omega, fun c z => b.2.2.2 c (a.2.2 c z)⟩
theorem quiet_counted {p : Lay B N (β × Notes N T)} {u w s} (h : Counted began u w s) (m : Makes (pairing · = 0) p)
    (e : Ends (fun y => Grows u.owned y.2.owned) p) :
    Tracks (Served (f := f) (S := S) ora k p w) s fun r => Counted began r.1.2 r.2 :=
  let ⟨a, spent, b, c⟩ := h
  (served_moves ho hB k (wt_makes m) e w a).imp fun _ _ x => ⟨x.2.1, spent, b.grow x.1 x.2.2.2, x.2.2.1.trans c⟩
attribute [local irreducible] adds in
theorem layer_counted (x : Up B N) {u w s} (h : Counted began u w s) :
    Tracks (Served (f := f) (S := S) ora k (layer K nb true pk tab x u) w) s fun r => Counted began r.1.2 r.2 := by
  cases x with
  | key => exact quiet_counted ho hB k h (.map _ (.call rfl)) fun _ => .inl rfl
  | outside => exact quiet_counted ho hB k h (.ite (.map _ (.call rfl)) trivial) (.ite (fun _ => .inl rfl) (.inl rfl))
  | seat => exact quiet_counted ho hB k h (.map _ (.call rfl)) fun _ => .inl rfl
  | aside =>
    exact quiet_counted ho hB k h (.ite (.bind (.call rfl) fun _ => .map _ (.call rfl)) trivial) (.ite (fun _ _ => .inl rfl) (.inl rfl))
  | ora => exact quiet_counted ho hB k h (.ite (.map _ (.call rfl)) trivial) (.ite (fun _ => .inl rfl) (.inl rfl))
  | go x e =>
    obtain ⟨m, z, v⟩ := w
    refine ((tracks_inside (leaves_both (leaves_below hB _ z) (hB.once x m z)) s).bind (f := fun r => pure (r.1, m, r.2, v))
      (P' := fun r s' => Counted began u r.2 s' ∧ r.2.1 = m ∧ ∀ a ∈ r.1, a.step matches .first .. → Leaves (fun y => (∃ n d x, y.1.1.2 = .echo n d x) →
        ¬ began r.2.2.1 a.run ∧ began y.2 a.run) ((ofCoins (B.go x 0 m)).serve Λ.host r.2.2.1)) fun r _ y => ?_).bind ?_
    · obtain ⟨a, spent, b, c⟩ := h
      exact ⟨⟨y.2 ▸ a, spent, b.grow (.inl rfl) y.1.1, c⟩, rfl, y.1.2⟩
    clear h
    rintro ⟨o, m', z, v⟩ s ⟨h, e', once⟩
    obtain rfl : m' = m := e'
    rcases o with _ | a
    · exact quiet_counted ho hB k h (.map _ (.call rfl)) fun _ => .inl rfl
    show Tracks (Served ora k (ite _ _ _) _) _ _
    split_ifs
    · exact h
    unfold moves
    dsimp only
    split
    case h_2 rid label e₁ =>
      split_ifs
      swap
      · exact h
      obtain ⟨hs, spent, b, c⟩ := h
      refine ((tracks_inside (leaves_both (leaves_below hB _ z) (once a rfl (by rw [e₁]))) s).bind (f := fun r => pure (r.1.1, r.1.2, r.2, v))
        (P' := fun r s' => s' = s ∧ r.2.2.2 = v ∧ (∀ c, began z c → began r.2.2.1 c) ∧
          ((∃ n d x, r.1.2 = .echo n d x) → ¬ began z a.run ∧ began r.2.2.1 a.run)) fun r _ y => ⟨y.2, rfl, y.1⟩).bind ?_
      rintro ⟨⟨r, done⟩, m, z', v'⟩ s' ⟨e₁, e₂, mono, new⟩
      obtain rfl : s = s' := e₁.symm
      obtain rfl : v = v' := e₂.symm
      show Tracks (Served ora k (ite _ _ _) _) _ _
      split_ifs with d
      swap
      · exact ⟨hs, spent, b.grow (.inl rfl) mono, c⟩
      replace d : ∃ n d x, done = .echo n d x := by cases done <;> first | exact ⟨_, _, _, rfl⟩ | cases d
      obtain ⟨b', c'⟩ := b.spend (new d).1 (new d).2 mono
      refine Tracks.imp (P := fun (r : (_ × Notes N T) × St B Λ) s => Grows u.owned r.1.2.owned ∧
        Moved began (m, z', v) #(mine u.owned a.run) r.2 s) (served_moves ho hB k (P := fun y : _ × Notes N T => Grows u.owned y.2.owned) ?_ ?_ _ hs)
        fun _ _ x => ⟨x.2.1, _, b'.grow x.1 x.2.2.2, x.2.2.1.trans (by dsimp only at c ⊢; omega)⟩
      swap
      · refine .bind _ fun _ => ?_
        exact adds_from _ _ _ _ _ _ rfl
      refine Wt.bind (m := 0) (wt_ring b a.run fun j => ?_) fun _ => wt_makes (adds_makes ..)
      by_cases kd : Keyed a.task a.seat j
      swap
      · rw [if_neg kd]; trivial
      rw [if_pos kd]
      rcases u.own a.run j with _ | s | _
      · trivial
      · exact .call (by simp [pairing])
      · dsimp only; split_ifs <;> first | exact .call (Nat.zero_le _) | trivial
    all_goals refine quiet_counted ho hB k h ?_ ?_
    all_goals repeat' first
      | with_reducible exact adds_makes .. | with_reducible exact adds_ends .. | exact .inl rfl
      | with_reducible refine Makes.allM (fun _ => ?_) _ | with_reducible refine Makes.family fun _ => ?_
      | (show Makes _ (pairs ..); unfold pairs) | with_reducible refine Makes.map _ ?_
      | with_reducible refine Makes.bind ?_ fun _ => ?_ | with_reducible refine Makes.ite ?_ ?_ | exact True.intro
      | exact Makes.call rfl | with_reducible refine Ends.ite ?_ ?_ | with_reducible refine Ends.bind _ fun _ => ?_
end Naming
open Classical
open Moulin.Proof.Late (Tracks)
open _root_.Common (Leaves)
variable {G : Setup} {T : Kinds} {α β I Q₀ : Type} {R₀ : Q₀ → Type} {N : Hosts G} {B : Net G T I R₀} {K : Kem} {nb : ℕ} {f : Public N → Prf G T}
  {Λ : Layer I R₀ α (Public N) Ans Bool} {S : Sight B Λ.σ} {began : Λ.σ → ℕ → Prop}
theorem tracks_read (z : Site) (s) : Tracks (read (cell Λ) z : Cells Λ T (Paired N T) _) s fun _ s' => s' = s := by
  rcases z with x | p <;> exact fun _ => rfl
theorem tracks_code (p : Code β) (s) : Tracks (run (cell Λ) p : Cells Λ T (Paired N T) β) s fun _ s' => s' = s := by
  induction p with
  | ret b => rfl
  | draw q g ih => exact fun b _ => ih b
  | ask z g ih => exact (tracks_read z s).bind fun r _ e => e ▸ ih r
theorem toPair_names (hB : Begins (Λ := closed Λ) B S began) (A) :
    Moulin.Proof.Late.Names (Fintype.card (Slot N)) ((toPair K Λ nb f S).run A ()) ∅ := by
  refine Tracks.names _ (Tracks.bind (P := fun y s => Counted (Λ := closed Λ) began y.2.2.1 y.2.2.2 s) (fun w _ => (tracks_code _ _).bind
    fun _ _ e => (tracks_inside (leaves_true _) _).bind
    fun _ _ y => ⟨(y.2.trans e).subset.trans (Finset.empty_subset _), ∅, ⟨nofun, nofun, nofun⟩, le_rfl⟩) fun y s h => Tracks.bind
      (Tracks.serve (I := fun t s => Counted (Λ := closed Λ) began t.2.1 t.2.2 s) (fun x t s h => ?_) _ h) fun r s h => ?_)
  · rcases x with x | z
    · show Tracks (ite (Fits x) _ _) _ _
      by_cases fit : Fits x
      swap
      · erw [if_neg fit]; exact h
      erw [if_pos fit]
      refine (tracks_code _ s).bind fun K' _ e => ?_
      rw [e]; erw [atop_host]
      refine (Naming.layer_counted ?_ hB t.1 x h).bind fun _ _ h => h
      exact ⟨fun _ _ _ _ => tracks_code _ _, fun _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩
    · exact (tracks_read z s).bind fun _ _ e => e ▸ h
  · obtain ⟨a, spent, -, c⟩ := h
    exact (tracks_inside (leaves_true _) _).bind fun _ _ y => y.2 ▸ (Finset.card_le_card a).trans (c.trans (Finset.card_le_univ _))
end MoulinUnaided.Whole.Pairwise.OnHosts.KemCode.Owes
