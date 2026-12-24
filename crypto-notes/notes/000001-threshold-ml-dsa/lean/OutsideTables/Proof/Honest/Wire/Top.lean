import OutsideTables.Proof.Honest.Wire.Run

/-! # Lists sign on messages, and all tests can pass together -/
noncomputable section
namespace OutsideTables.Wire
namespace Calm
open Common Common.KeyOnly Finset Function Classical
open Common.LowBits (fixed_map)
open MoulinTables (Name Item Fp)
open MoulinTables.Honest (calm honest_member)
open OutsideTables.Honest
variable {p : Profile} {R : Rings p} {H : Bytes → Out} {g : Tables R} {C C' : Finset p.Helper} {Cs : Finset p.Holder} {cap : ℕ} {key : Key}
  {v : Choices p} {named : p.Helper → KeyPart R} {ν : Named R} {msg msg' : Bytes} {i₀ : ℕ} {ε ε' : ℝ} {s : State R}

theorem call_mem {x : Call p} (hx : Plain x) (hk : s.book.key = some key.pub) {z}
    (hz : z ∈ (lawWith (wired H key) (s.book.act C Cs cap True key.pub x) s.1.2).support) :
    ∃ r ∈ (host H g C C' Cs cap key (.inr (.call x)) s).support, r.2 = s.put z.1.2 z.2 := by
  refine ⟨((z.1.1, messageAt g C Cs z.1.2 0 x z.1.1), s.put z.1.2 z.2), ?_, rfl⟩
  show _ ∈ (fixed (oracles H g) ((fun r => (r.1, r.2, s.2)) <$> move C C' Cs cap key (.call x) s.1)).support
  rw [fixed_map, move, if_pos hx, fixed_sending, step_key hk, PMF.map_comp]
  exact (PMF.mem_support_map_iff _ _ _).2 ⟨z, hz, rfl⟩
variable (H key v msg msg' i₀) in
/-- The draws of the point. -/
def want (Z : ℕ → p.Helper → Pair) : (x : Bytes ⊕ Move R) → State R → Two (fun _ => Out) Move.Reply x × State R → Prop
  | .inr (.call (.kit κ _)), _, r => Wanted H key i₀ v msg msg' κ.unpair.2 (r.2.1.2.items.kits κ)
  | .inr (.call (.nonce a known)), _, r => r.2.1.2.items.nonces a = calm (p := p.helpers) key known
  | .inr (.hand a ..), s, r => ∀ n < v.stock, r.2.2 (nameOf 0 n) = s.2 (nameOf 0 n) + Z n a
  | .inr (.call (.plus ..)), _, r => Still r.2.1.2
  | _, _, _ => True
theorem guide_real : Guide H g C C' Cs cap key v named ν msg msg' i₀ (host H g C C' Cs cap key) False 0 :=
  ⟨fun _ _ => subset_rfl, nofun, nofun, nofun, nofun⟩
theorem guide_point (runs : Stands C Cs cap v key) (f : Fine C C' Cs R ε ε') (tame : Tame v H key msg msg') {Z : ℕ → p.Helper → Pair}
    (hZ : ∀ n a, Within C (nameOf 0 n) a (Z n a)) :
    Guide H g C C' Cs cap key v named ν msg msg' i₀ (prefer (host H g C C' Cs cap key) (want H key v msg msg' i₀ Z)) True Z where
  sub _ _ _ hr := (mem_prefer hr).1
  kit _ n s hk new := All.call (x := Sum.inr _) fun r hr => by
    obtain ⟨z, hz, w⟩ := kit_wanted (V := s.1.2) runs tame i₀ n (nameOf 0 n) (v.pool n)
    obtain ⟨y, hy, e⟩ := call_mem (H := H) (g := g) (C := C) (C' := C') (Cs := Cs) (cap := cap) (x := .kit (nameOf 0 n) (v.pool n)) trivial hk
      (z := ((some z.1, { s.book with made := insert (.kit (nameOf 0 n)) s.book.made }), z.2))
      (by rw [Book.act, if_neg new]; exact mem_lawWith_map.2 ⟨z, by rw [law_vault]; exact hz, rfl⟩)
    have := (mem_prefer hr).2 ⟨y, hy, by simp only [want, e, Nat.unpair_pair]; exact w⟩
    simpa only [want, Nat.unpair_pair] using this
  nonce _ n s hk new := All.call (x := Sum.inr _) fun r hr => by
    obtain ⟨z, hz, w⟩ := nonce_calm (key := key) (V := s.1.2) (nameOf 0 n) (v.cover n)
    obtain ⟨y, hy, e⟩ := call_mem (H := H) (g := g) (C := C) (C' := C') (Cs := Cs) (cap := cap) (x := .nonce (nameOf 0 n) (v.cover n)) trivial hk
      (z := ((some z.1, { s.book with made := insert (.attempt (nameOf 0 n)) s.book.made }), z.2))
      (by rw [Book.act, if_neg new]; exact mem_lawWith_map.2 ⟨z, by rw [law_vault]; exact hz, rfl⟩)
    exact (mem_prefer hr).2 ⟨y, hy, by simp only [want, e]; exact w⟩
  hand _ a ha s b := All.call (x := Sum.inr _) fun r hr => by
    obtain ⟨ok, -, -, fit, -, -, hc, -⟩ := runs
    let u : Fin p.most → Pair := fun i => if i < v.stock then Z i a else 0
    refine (mem_prefer hr).2 ⟨(some (handAt g C Cs (pointsOf g C' key named ν s.1.2.items a) (namedOf named ν) key.1.2 a u 0 v.order),
      s.handed cap v named ν a u), ?_, ?_⟩
    · show _ ∈ (fixed (oracles H g) (noting C C' Cs cap key (.hand a 0 ν) s)).support
      rw [hand_law f fit hc ha b]
      refine (PMF.mem_support_map_iff _ _ _).2 ⟨u, LowBits.mem_support_each.2 fun i => ?_, rfl⟩
      simp only [u]
      split_ifs
      exacts [mem_noise ok ha (hZ _ _) _ _, (PMF.mem_support_pure_iff _ _).2 rfl]
    · intro n hn
      simp [State.handed, beyond_lt _ (hn.trans_le fit.2.1), hn, u]
  plus _ e l i s hk st := All.call (x := Sum.inr _) fun r hr => by
    obtain ⟨z, hz, w⟩ := plus_still (key := key) st e l i
    obtain ⟨y, hy, e'⟩ := call_mem (H := H) (g := g) (C := C) (C' := C') (Cs := Cs) (cap := cap) (x := .plus e l i) trivial hk (z := ((z.1, s.book), z.2))
      (by rw [Book.act]; exact mem_lawWith_map.2 ⟨z, by rw [law_vault]; exact hz, rfl⟩)
    exact (mem_prefer hr).2 ⟨y, hy, by simp only [want, e']; exact w⟩
/-- Oracles with zero streams, unit keys and factors, and commitments that tell the true accept token from all other values. -/
def apart (ν : Named R) : Tables R
  | .oracle (.show n a _ x) => if x = (ν.token n a).2 true then 0 else 1
  | .locks => 1 | .guards _ => (0, 1)
  | .oracle (.commit ..) | .oracle (.wrap ..) | .oracle (.cover ..) | .rows _ | .parts _ | .seeds _ | .makers _ | .pads _ | .mac .. => 0
theorem shut_apart (ok : p.Ok) (hC : #C ≤ p.h) : Shut C Cs v (apart ν) ν := fun i _ i' _ => by
  obtain ⟨a, ha, c⟩ := honest_member (p := p.helpers) (S := univ.map ⟨_, ok.keepers.1 (.attempt (nameOf 0 i))⟩) (C := C) (by simp) hC
  obtain ⟨t, -, rfl⟩ := mem_map.1 ha
  refine ⟨t, c, ?_⟩
  simp [apart]
end Calm
open Common Calm Honest
theorem signsOnMessages : SignsOnMessages := fun p R C C' Cs cap v named ν H g key msg msg' ε ε' runs f shut r hr =>
  ((guide_real (i₀ := 0)).run runs f shut nofun r (noted_eq H g C C' Cs cap key _ ▸ hr)).1
theorem maySignOnMessages : MaySignOnMessages := fun p R C C' Cs cap v named ν H key msg msg' ε ε' i runs f tame hi => by
  refine ⟨⟨_, shut_apart runs.1 runs.2.1⟩, fun g shut => ?_⟩
  choose Z hZ wZ using fun n => exists_within runs.1 runs.2.1 (nameOf 0 n) (target C v (nameOf 0 n))
  have G := guide_point (g := g) (named := named) (ν := ν) (i₀ := i) runs f tame wZ
  obtain ⟨r, hr⟩ := (lawWith (prefer (host H g C C' Cs cap key) (want H key v msg msg' i Z)) (coordinate C Cs v named ν msg msg') (({}, {}), 0)).support_nonempty
  refine ⟨r, noted_eq H g C C' Cs cap key _ ▸ mem_of_sub G.sub hr, (G.run runs f shut (fun _ n => ⟨fun a c => ?_, hZ n⟩) r hr).2 trivial tame hi⟩
  exact Prod.ext ((wZ n a).1 fun x => (Finset.mem_sdiff.1 x).2 c) ((wZ n a).2 fun x => (Finset.mem_sdiff.1 x).2 c)

end OutsideTables.Wire
