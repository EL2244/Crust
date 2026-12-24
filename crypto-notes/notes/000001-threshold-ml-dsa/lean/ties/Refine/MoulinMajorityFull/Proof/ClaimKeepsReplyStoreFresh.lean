import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyBranch
import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyStoreFreshGate
import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyStoreTie
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}
variable {k : Kit G} {N : ℕ} {fin : α → St G → Dn G β} {out : β → D G (Bool × Win)}
  {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} {X : Tables} {pq : QParts B W}
  {n : ℕ} {hist : List Point} {w : World (partyQ (G := G) pq) X} {t : Beside k N fin out last}

theorem Tied.stored_host (ht : Tied k N fin out last X pq n hist w t) {e : KeptShare G} (he : e ∈ t.st.stored) :
    k.host e.party = e.host := by
  obtain ⟨a, b, h1, h2⟩ := (ht.disks e.host).ofStored e he rfl
  obtain ⟨e', he', u1, u2, u3, -⟩ := (ht.disks e.host).toStored a b h2
  rwa [ht.stored.once e' he' e he u1 (u3.trans h1)] at u2

theorem Tied.duty_hash (ht : Tied k N fin out last X pq n hist w t) {ρ : ℕ} {y y' : Bytes} (h : (ρ, y) ∈ t.held.committees)
    (h' : (ρ, y') ∈ t.held.committees) : y = y' := by
  rw [ht.committees.duty] at h h'
  obtain ⟨x, hx, e⟩ := List.mem_map.1 h
  obtain ⟨x', hx', e'⟩ := List.mem_map.1 h'
  obtain ⟨e1, rfl⟩ := Prod.mk.inj e
  obtain ⟨e2, rfl⟩ := Prod.mk.inj e'
  have m : ∀ z ∈ t.st.committees, (z.1, z.2.1) ∈ w.committees := fun z hz => ht.committees.world ▸ List.mem_map_of_mem hz
  have := ht.ledger.committeesOnce _ (m x hx) _ (m x' hx') (.inl (e1.trans e2.symm))
  rw [ht.committees.hashes x hx, ht.committees.hashes x' hx', (Prod.mk.inj this).2]

theorem Tied.duty_number (ht : Tied k N fin out last X pq n hist w t) {ρ ρ' : ℕ} {y : Bytes} (h : (ρ, y) ∈ t.held.committees)
    (h' : (ρ', y) ∈ t.held.committees) : ρ = ρ' := by
  rw [ht.committees.duty] at h h'
  obtain ⟨x, hx, e⟩ := List.mem_map.1 h
  obtain ⟨x', hx', e'⟩ := List.mem_map.1 h'
  obtain ⟨rfl, e1⟩ := Prod.mk.inj e
  obtain ⟨rfl, e2⟩ := Prod.mk.inj e'
  rw [ht.committees.inj x hx x' hx' (e1.trans e2.symm)]

theorem party_fresh (ht : Tied k N fin out last X pq n hist w t) {h : Party G} {e : KeptShare G} (hseat : k.host e.party = h)
    (hfresh : ∀ e' ∈ t.st.stored, e'.host = h → e'.committee ≠ e.committee) (hdr : (G.committee e.party, e.committee) ∈ t.held.committees) :
    ∀ e' ∈ t.st.stored, e'.party ≠ e.party := by
  intro e' he' hs
  obtain ⟨-, -, -, -, -, -, hr⟩ := ht.ledger.storedRep e' he'
  exact hfresh e' he' (by rw [← ht.stored_host he', hs, hseat]) (ht.duty_hash (hs ▸ hr) hdr)

theorem core_fresh (ht : Tied k N fin out last X pq n hist w t) {j : Party G} (hs : ∀ e' ∈ t.st.stored, e'.party ≠ j) :
    ∀ y ∈ t.state.stored, y.1 ≠ j := by
  intro y hy hj
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
  have hi' : i < t.st.stored.length := ht.ledger.recs.1 ▸ hi
  obtain ⟨y', h1, h2, -⟩ := ht.ledger.recs.2 i _ (List.getElem?_eq_getElem hi')
  rw [List.getElem?_eq_getElem hi] at h1
  obtain rfl := Option.some_inj.1 h1
  exact hs _ (List.getElem_mem hi') (h2.symm.trans hj)

theorem Tied.disk_home (ht : Tied k N fin out last X pq n hist w t) {y : Party G × Report} (hy : y ∈ t.held.disk) :
    (G.committee y.1, y.2.committee) ∈ t.held.committees := by
  obtain ⟨e, he, u1, u2, -⟩ := (ht.disks (k.host y.1)).ofDuty y hy rfl
  obtain ⟨-, -, -, -, -, -, hr⟩ := ht.ledger.storedRep e he
  rwa [u1, u2] at hr

theorem rec_same (ht : Tied k N fin out last X pq n hist w t) {r0 : Saved}
    (hs : ∀ y ∈ t.held.disk, y.2.name = (r0.report X).name → y.2 = r0.report X) :
    ∀ h' a' r', w.HoldsShare k h' a' r' → r'.called = r0.called → r'.report X = r0.report X := by
  rintro h' a' r' ⟨-, -, b, hb, hr⟩ hc
  obtain ⟨e, -, -, -, -, r, u1, -, -, -, u2⟩ := (ht.disks h').toStored a' b hb
  obtain rfl := savedIn_same hr u1
  exact hs _ u2 hc

theorem report_same (ht : Tied k N fin out last X pq n hist w t) (hs : NamesSeen X hist t) {u h y cm pr n' f c p rn shown s' d' b' pts}
    (hfw : Forwarded N fin out k last X t u h y cm pr n' f c p rn shown s' d' b' pts) (hc : ¬ Collides X hist pts)
    {j : Party G} {rep : Report} (hd : d'.disk = (j, rep) :: t.held.disk) (hr : (G.committee j, rep.committee) ∈ t.held.committees) :
    ∀ y ∈ t.held.disk, y.2.name = rep.name → y.2 = rep := by
  obtain ⟨r1, b1, l1, h1, y', l2, q', h2, -, rfl⟩ := hfw.hedge
  have n1 : OneName.Named X (hist ++ l1) t.held b1.1.1 :=
    hs.named.same (List.subset_append_left ..) rfl rfl (OneName.lower_closes h1 nofun nofun nofun).2
  have n2 := OneName.named_respond h2 n1
  have sub : hist ++ l2 ⊆ hist ++ (l2 ++ q') := by rw [← List.append_assoc]; exact List.subset_append_left ..
  intro x hx hn
  exact OneName.Reported.same (hs.clean.step hc) (y := x) (y' := (j, rep))
    ((n2.disk x (hd ▸ List.mem_cons_of_mem _ hx)).mono sub) ((n2.disk _ (hd ▸ List.mem_cons_self)).mono sub) hn
    fun e => ht.duty_number (ht.disk_home hx) (e ▸ hr)

theorem store_unmet (ht : Tied k N fin out last X pq n hist w t) (hs : NamesSeen X hist t) {u h y cm pr n' f c p rn shown s' d' b' pts}
    (hfw : Forwarded N fin out k last X t u h y cm pr n' f c p rn shown s' d' b' pts) (hc : ¬ Collides X hist pts)
    {e : KeptShare G} {r0 : Saved} {zc : Party G × KeyInfo × Vals} (hseat : k.host e.party = h)
    (hfresh : ∀ e' ∈ t.st.stored, e'.host = h → e'.committee ≠ e.committee) (hdr : (G.committee e.party, e.committee) ∈ t.held.committees)
    (hro : hashOf X r0.committee = e.committee) (hd : d'.disk = (e.party, r0.report X) :: t.held.disk) (hz : zc.1 = e.party) :
    (∀ y ∈ t.held.disk, y.2.name = (r0.report X).name → y.2 = r0.report X) ∧
      (∀ h' a' r', w.HoldsShare k h' a' r' → r'.called = r0.called → r'.report X = r0.report X) ∧
      (∀ e' ∈ t.st.stored, e'.party ≠ e.party) ∧ ∀ y ∈ t.state.stored, y.1 = zc.1 → y.2.1 ≠ zc.2.1 :=
  have a := report_same ht hs hfw hc hd (show (G.committee e.party, hashOf X r0.committee) ∈ _ from hro ▸ hdr)
  have b := party_fresh ht hseat hfresh hdr
  ⟨a, rec_same ht a, b, fun y hy e1 _ => core_fresh ht b y hy (e1.trans hz)⟩
end Refine.MoulinMajorityFull
