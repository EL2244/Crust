import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordA1Tie
import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordH1Cert
open Moulin.Proof.Box MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}
variable (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win))
  (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (pq : QParts B W) (r : Rest) (M : ℕ)
theorem approve_certAsked {k : Kit G} {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} {X : Tables} (N : ℕ) (s : St G)
    (h : Party G) (p : Proc G) (hp : s.procs h = some p) (f : Fault) (df c m : Bytes) (c₀ : ℕ)
    (hpass : s.Passes k N h p (.approve df c m) ∧ c₀ < 2 ^ 64) (z : Hosts G × Lower k last × List Point) :
    WpRun k last X (St.ask k N s h (.approve df c m) f c₀) z fun _ z' => CertAsked df z'.2.2 := by
  have h3 : St.Passes k N s h p (.approve df c m) ∧ c₀ < 2 ^ 64 ∧
      (f.fails = true → ∀ d', Public.approve df c m ≠ .start d' ∧ Public.approve df c m ≠ .join d') :=
    ⟨hpass.1, hpass.2, fun _ _ => ⟨nofun, nofun⟩⟩
  simp only [St.ask, hp, if_pos h3]
  rw [if_neg (fun e => e), wpRun_map, show Proc.word k h { p with calls := p.calls + 1 } f (.approve df c m) =
    certRead df >>= fun _ => if Formed' c then Proc.approve k h { p with calls := p.calls + 1 } df c m
      else pure (false, { p with calls := p.calls + 1 }) from rfl, wpRun_bind]
  exact (wpRun_certAsked df z).mono fun _ z₁ u => (wpRun_grow _ z₁).mono fun _ _ e => u.grow e
theorem keeps_approve (hR : Reach k M) (d : Drawn) (h : Party G) (df c m : Bytes) (f : Fault) (c₀ : ℕ) :
    StepKeeps k N fin out last pq r M d (.ask h (.approve df c m) f c₀) := by
  refine keeps_word_frame k N fin out last pq r M d h (.approve df c m) trivial f c₀ ?_
  intro n w t hist u q p ht _ hq hp hpass z s' d' b' asked hst hrun _
  have hh : ∀ y ∈ hist, y ∈ hist ++ asked := fun y hy => List.mem_append_left _ hy
  have hgood : ∀ y ∈ hist ++ asked, ¬ Bad (Tables.of k r d) y := good_keep ht.good _ u asked hst
  have hc : ¬ Collides (Tables.of k r d) hist asked := fun e => hst ⟨rfl, Or.inr (Or.inr e)⟩
  have ho := ownAgree_of ht hq hp (box := ⟨u, f, w.disk h, c₀⟩) rfl
  have hfit := ht.fit h
  have serves := certServes_of (approve_certAsked N t.st h p hp f df c m c₀ hpass _ _ _ hrun)
    fun y hy => hgood y (List.mem_append_right _ hy)
  rcases (run_approve N t.st h p hp f df c m c₀ t.held (feedBelow t u) _ _ hrun).2.2 hpass with
    ⟨x, e, sn, a, e1, e2, ask⟩ | ⟨a, e1, sn, e2⟩
  · have ee := own_eq hc a.2.2 ask
    have hw : Words.word _ (wordIn q ⟨u, f, w.disk h, c₀⟩) (.approve df c m) = _ :=
      (if_pos serves).trans (q_approve_true (takes_iff_keysOk k r d) ho m a ee)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
    have e3 : d' = { t.held with approved := (h, x.name, formatted c m) :: t.held.approved, seen := sn } := by
      rw [← ee]; exact e2
    have hn : x.name.length = 64 := a.2.2.2.1.2.1
    have hm : (formatted c m).length < 2 ^ 100 := by
      have h1 := hpass.1.2.1 c (by simp [Public.strings])
      have h2 := hpass.1.2.1 m (by simp [Public.strings])
      simp only [formatted, List.length_append, List.length_cons, List.length_nil]; omega
    have hA := ht.approvals h q p hq hp
    obtain ⟨-, ⟨old, y, σ, hv, -⟩, -⟩ := a
    subst e3
    erw [hw]
    refine ⟨take_shows w h _ _ _ (by rfl) hfit, ?_⟩
    refine tied_adds (dv := t.held.vouched) ht hh hgood hq hp (box := ⟨u, f, w.disk h, c₀⟩) rfl ?_
      (fun h' ne _ _ hA' => approvedTied_beside hA' hh ne rfl) ?_
    · exact approvedTied_add (p := p) (q := wordIn q ⟨u, f, w.disk h, c₀⟩)
        (by refine hA.congr ?_ ?_ ?_ ?_ ?_ ?_ (Nat.le_refl _) <;> rfl) hh hn hm (Or.inl ⟨rfl, by simp [formatted]⟩)
        (List.mem_append_right _ ask.2.2) (approval_apart hc hA hn hm ask.2.2) rfl rfl rfl rfl
    · exact ledgerTied_adds ht.ledger hq hp rfl hfit (fun L e he hz => step_approve L e he hz (fileReport_of_fileVal hv))
        (fun _ _ u => Or.inl u) (fun y hy => (List.mem_cons.1 hy).elim (fun e => Or.inr (by simp [e])) Or.inl) rfl rfl
  · have hw : Words.word _ (wordIn q ⟨u, f, w.disk h, c₀⟩) (.approve df c m) = _ :=
      (if_pos serves).trans (q_approve_false (takes_iff_keysOk k r d) ho m a)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
    have e3 : d' = { t.held with seen := sn } := e2
    subst e3
    erw [hw]
    exact ⟨take_shows w h _ _ _ (by rfl) hfit,
      tied_unmoved ht hh hgood hq hp (box := ⟨u, f, w.disk h, c₀⟩) rfl (Or.inl ⟨_, _, _, rfl⟩) sn⟩
end Refine.MoulinMajorityFull
