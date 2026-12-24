import RobustTables.Witness.Controls.Serve
import RobustTables.Witness.Controls.Refused

/-! # Controls: (Z2) needs a showing, and a position whose body was sent -/
noncomputable section
namespace RobustTables.Witness.Controls.Bare
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores (Chal)
open MoulinTables.Witness (Same Steady few one_ok top_passes)
open MoulinTables.Wire.Witness.Controls (release rare)

section Values
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {ε : ℝ}
/-- **On values: the points of (Z2) of any `f + 1` parties give `μ + c s₁`,** each place at its lane. -/
theorem points_open (hR : X.R.Ok ε) (hf : #C' = p.f) (key : Key) (D : Desk X.R) (V : Vault p) (v : View p) (i : ℕ) (c : Chal) {S : Finset p.Party}
    (hS : p.f < #S) (t : Fin (5 * 256)) (s : Fin (p.T - p.f)) (hs : s.val = t.val % (p.T - p.f)) :
    ∑ j ∈ S, X.R.ptsQ.weight (X.R.lanes.x s) S j * placesAt C' key D V v i c j t = answer key V (position v i).attempt c t := by
  have lin (y : Vec 5 Fq) : scale c y t = ∑ l, scale c (Pi.single l (1 : Fq)) t * y l := by
    conv_lhs => rw [show y = ∑ l, y l • Pi.single l (1 : Fq) from funext fun a => by simp [Finset.sum_apply, Pi.single_apply], scale_sum, Finset.sum_apply]
    exact sum_congr rfl fun l _ => by rw [scale_smul]; exact mul_comm _ _
  refine Points.Shares.interpolate (S := Set.univ) (d := #C') ?_ (Set.subset_univ _) (by omega)
  refine ((Points.shares_fill (hR.lanes s) _ C' ((V.nonces (position v i).attempt).mask t) ((D.at' (some (.attempt (position v i).attempt))).μ · t)).add
    (Points.Shares.sum univ fun l _ => (Points.shares_fill (hR.lanes s) _ C' (modq key.2.1 l) ((D.at' none).s₁ s · l)).const_mul
      (scale c (Pi.single l (1 : Fq)) t))).congr (fun j _ => ?_) (by rw [answer, Pi.add_apply, modq_scale, lin])
  simp only [placesAt, places]
  rw [sum_eq_single_of_mem s (by simp [hs]) fun u hu ne => absurd (Fin.ext ((mem_filter.1 hu).2.trans hs.symm)) ne, lin]
/-- A given value is the accept seed of a party outside `C⁺` with a chance of at most `ε`. -/
theorem seed_rare (hR : X.R.Ok ε) (m : Named X.R) {j : p.Party} (hj : j ∉ C') (k : X.R.K) :
    mean (unif (KitKeys X.R)) (fun s => ind (k = m.accept C' s j)) ≤ .ofReal ε := by
  have swap := mean_unif_equiv (Involutive.toPerm (fun y : KitKeys X.R × X.R.K => (update y.1 j ((y.2, (y.1 j).1.2), (y.1 j).2), (y.1 j).1.1)) fun y => by simp)
    fun y => ind (k = m.accept C' y.1 j)
  rw [mean_unif_prod, mean_unif_prod] at swap
  simp only [mean_const, Involutive.coe_toPerm] at swap
  rw [← swap]
  refine mean_le _ fun s _ => (mean_mono _ fun b _ => ind_mono fun z => ?_).trans (rare hR.large.1 one_ne_zero (k - (s j).1.2))
  change k = m.accept C' (update s j ((b, (s j).1.2), (s j).2)) j at z
  simp only [Named.accept, Named.seeds, if_neg hj, update_self] at z
  rw [z]; ring
/-- **The true rule, on one move from any state.** (Z2) gives nothing and changes nothing on a position whose body was not sent, and on a value that is not the
accept seed. For a party outside `C⁺` a given value is this seed with a chance of at most `ε`. -/
theorem places_kept (hR : X.R.Ok ε) (G : Fix X) (Q : ℕ) (key : Key) (W : X.Held) (V : Vault p) (j : p.Party) (n : Name) (i : Fin 16) (k : X.R.K) :
    ((∀ o ∈ W.seen j n, o.sent ≤ i.val ∨ k ≠ acceptOf G C' W.desk (position o.view i).kit j) →
      fixed G.rear (step C C' Q key (.places j n i k) (W, V)) = .pure (none, W, V)) ∧
    (j ∉ C' → ∀ κ, mean (unif (KitKeys X.R)) (fun s => ind (k = (W.desk.at' (some (.kit κ))).accept C' s j)) ≤ .ofReal ε) := by
  refine ⟨fun h => ?_, fun hj κ => seed_rare hR _ hj k⟩
  rw [← stepBy_all]
  cases ho : W.seen j n with
  | none => simp only [stepBy, onShowingBy, ho]; rfl
  | some o => exact places_refused ho ((h o ho).imp (⟨trivial, ·⟩) (⟨trivial, ·⟩))
end Values

variable {X : Firm (few 0)} {r : Rules X} {G : Fix X} {key : Key} {ε : ℝ} {msg : Bytes} {c : Chal} {F : X.Front} {W : X.Held} {V : Vault (few 0)} {Q : ℕ}
theorem allows (three : Threes X) (l : Listing (few 0)) : X.Allows (.list 0 l) := fun y _ => by simp [makers, three.crew]

/-! ## No showing -/
def sole (msg : Bytes) : Listing (few 0) := ⟨{0}, msg, 0, [⟨0, 0, 0⟩]⟩
/-- One batch, and a list of one position up to its Release. -/
def released (msg : Bytes) : X.Player (View (few 0) × Mail X) := do stockUp 0 (fun _ => ∅) 1; serveOn 0 (sole msg) 1
theorem sole_ends (ok : X.Fine ∅ ∅ ε) (three : Threes X) (hc : Steady G.H key msg c) (h : Stocked key 0 (fun _ => ∅) 1 1 F W) :
    Ends r ∅ ∅ Q G key (Served G key 0 (sole msg) 1 c F W V) (serveOn 0 (sole msg) 1) (F, W, V) :=
  on_serve one_ok ok.ok.rings rfl hc h.keyed rfl (by simp [sole]) (allows three _) (by simp [sole, Listing.items, h.marks, h.took, number])
theorem released_ends (ok : X.Fine ∅ ∅ ε) (three : Threes X) (hk : KeyTest key.2) (hc : Steady G.H key msg c) :
    Ends r ∅ ∅ 1 G key (fun y s => ∃ F W V, Stocked key 0 (fun _ => ∅) 1 1 F W ∧ Served G key 0 (sole msg) 1 c F W V y s) (released msg) ({}, {}, {}) :=
  ends_then (stockUp_ends ok three (by simp) hk (by simp) le_rfl) fun _ _ _ _ h => (sole_ends ok three hc h).mono fun _ _ s => ⟨_, _, _, h, s⟩
theorem released_fails (ok : X.Fine ∅ ∅ ε) (three : Threes X) (hk : KeyTest key.2) (hc : Steady G.H key msg c) (short : size key.2.1 ≤ 4 ∧ size key.2.2 ≤ 4) :
    ∃ y ∈ (fixed G.all (runBy r ∅ ∅ 1 key (released msg) ({}, {}, {}))).support, ¬ y.2.2.2.Passes key ⟨0, 0, 0⟩ c := by
  obtain ⟨k, x, a, b, no⟩ := refused_steady one_ok short.1 short.2 hk hc
  obtain ⟨y, hy, e⟩ := stockUp_reaches (r := r) (G := G) (j := 0) (K := fun _ => ∅) (m := 1) ok three (by simp) hk (by simp) le_rfl (ks := fun _ => k)
    (xs := fun _ => x) fun _ => ⟨a, b⟩
  obtain ⟨z, hz⟩ := (fixed G.all (runBy r ∅ ∅ 1 key (serveOn 0 (sole msg) 1) y.2)).support_nonempty
  have s := (sole_ends ok three hc (stockUp_ends ok three (by simp) hk (by simp) le_rfl y hy) z hz).same
  exact ⟨z, mem_seq.2 ⟨y, hy, hz⟩, no _ _ ((congrFun s.2.1 0).trans (e 0 one_pos).1) ((congrFun s.1 0).trans (e 0 one_pos).2)⟩
/-- The same, and then (Z2) with the value `k`. -/
def unshown (msg : Bytes) (k : X.R.K) : X.Player (Option (Vec 5 Fq)) := do
  let _ ← released msg; let z ← late (.places 0 0 0 k); pure z

/-- **Played: (Z2) with no showing.** One holder signs alone, and the message has the challenge `c`. With the test on the showing dropped, each value `k` draws
`μ + c s₁` at each end of the run, and some end has the test refused. In the true game the same script gets nothing unless `k` is the accept seed. -/
theorem showing_played (ok : X.Fine ∅ ∅ ε) (three : Threes X) (hk : KeyTest key.2) (hc : Steady G.H key msg c) (short : size key.2.1 ≤ 4 ∧ size key.2.2 ≤ 4) (k : X.R.K) :
    let run := fixed G.all (runBy { showing := False } ∅ ∅ 1 key (unshown msg k) ({}, {}, {}))
    (∀ y ∈ run.support, y.1 = some (answer key y.2.2.2 0 c)) ∧ (∃ y ∈ run.support, ¬ y.2.2.2.Passes key ⟨0, 0, 0⟩ c) ∧
    (k ≠ ({} : Named X.R).accept ∅ (G.table (.kitKeys 0)) 0 → ∀ y ∈ (fixed G.all (played ∅ ∅ 1 key (unshown msg k))).support, y.1 = none) := by
  have last {y s F W V} (h : Stocked key 0 (fun _ => ∅) 1 1 F W) (sv : Served G key 0 (sole msg) 1 c F W V y s) : Ends { showing := False } ∅ ∅ 1 G key
      (fun z s' => z = some (answer key s'.2.2 0 c) ∧ s'.2.2 = s.2.2) (late (.places 0 0 0 k) >>= fun z => pure z) s := by
    obtain ⟨F', W', V'⟩ := s
    obtain ⟨D, hv⟩ := sv.view
    have sn : W'.seen 0 0 = some ⟨y.1, [c], 1⟩ := (congrFun sv.seen 0).trans (update_self ..)
    have ls : W'.desk.book.lists 0 0 = some ⟨y.1, [c], 1⟩ := (congrFun sv.list 0).trans (update_self ..)
    have hD := show_open (G := G) (C := ∅) (C' := ∅) (Q := 1) (V := V') (i := 0) (k := k) (sv.desk.2.1.trans h.keyed) ls one_pos
    refine late_gives trivial (places_gives (i := 0) sn ⟨sv.holds ▸ Set.mem_insert .., fun _ => one_pos⟩ False.elim hD) (ends_pure ⟨?_, rfl⟩)
    rw [placesAt_alone one_pos, hv]; rfl
  refine ⟨fun y hy => (ends_seq ((released_ends ok three hk hc).mono fun _ _ ⟨_, _, _, h, sv⟩ => last h sv |>.mono fun _ _ e => e.1) y hy :), ?_, fun ne => ?_⟩
  · obtain ⟨y, hy, no⟩ := released_fails (r := { showing := False }) ok three hk hc short
    obtain ⟨_, _, _, h, sv⟩ := released_ends ok three hk hc y hy
    obtain ⟨z, hz⟩ := (fixed G.all (runBy { showing := False } ∅ ∅ 1 key (late (.places 0 0 0 k) >>= fun z => pure z) y.2)).support_nonempty
    exact ⟨z, mem_seq.2 ⟨y, hy, hz⟩, (last h sv z hz).2 ▸ no⟩
  · rw [← runBy_all]
    refine ends_then (P := fun z _ => z = none) (released_ends ok three hk hc) fun y _ W' _ ⟨_, W, _, h, sv⟩ => ?_
    obtain ⟨D, hv⟩ := sv.view
    have sn : W'.seen 0 0 = some ⟨y.1, [c], 1⟩ := (congrFun sv.seen 0).trans (update_self ..)
    have nm : W'.desk.named = W.desk.named := sv.desk.1
    refine late_gives trivial (places_refused sn (.inr ⟨trivial, fun e => ne (e.trans ?_)⟩)) (ends_pure rfl)
    rw [hv, acceptOf, Desk.at', nm, h.zero.2]; rfl

/-! ## A position whose body was not sent -/
def both (msg : Bytes) : Listing (few 0) := ⟨{0}, msg, 0, [⟨0, 0, 0⟩, ⟨1, 0, 1⟩]⟩
def rest (msg : Bytes) : Listing (few 0) := ⟨{0}, msg, 1, [⟨1, 0, 1⟩]⟩
/-- A list of two positions, of which the first is masked, released and reclaimed, and a second list on the attempt and the kit that this frees. It gives the seed
and the response that open in the second list. -/
def twoLists (msg : Bytes) : X.Player (X.R.K × Vec 5 Fq) := do
  let y ← serveOn 0 (both msg) 1; let a ← openFirst 0 y
  let _ ← late (.show 0 0 0 a.1)
  let y' ← serveOn 0 (rest msg) 1; let b ← openFirst 0 y'
  pure b
/-- These lists, and (Z2) at position 1 of the first list with the seed that has opened. It gives the response less the answer. -/
def unsent (msg : Bytes) : X.Player (Option (Vec 5 Fq)) := do
  let b ← twoLists msg; let z : Option (Vec 5 Fq) ← late (.places 0 0 1 b.1)
  pure (z.map (b.2 - ·))
/-- Both tests pass on true values. -/
def Pass (key : Key) (V : Vault (few 0)) (c : Chal) : Prop := V.Passes key ⟨0, 0, 0⟩ c ∧ V.Passes key ⟨1, 0, 1⟩ c
theorem twoLists_ends (ok : X.Fine ∅ ∅ ε) (three : Threes X) (hc : Steady G.H key msg c) (h : Stocked key 0 (fun _ => ∅) 2 2 F W) (pass : Pass key V c) :
    Ends r ∅ ∅ Q G key (fun b s => b = (acceptOf G ∅ s.2.1.desk 1 0, answer key V 1 c) ∧ Same V s.2.2 ∧ (0, 0) ∈ s.2.1.holds ∧
      s.2.1.desk.book.lists 0 0 = none ∧ ∃ v, s.2.1.seen 0 0 = some ⟨v, [c], 1⟩ ∧ position v 1 = ⟨1, 0, 1⟩) (twoLists msg) (F, W, V) := by
  have hR := ok.ok.rings
  unfold twoLists
  refine ends_then (on_serve (l := both msg) one_ok hR rfl hc h.keyed rfl (by simp [both]) (allows three _)
    (by simp [both, Listing.items, h.marks, h.took, number])) fun y F₁ W₁ V₁ s => ?_
  obtain ⟨D, hv⟩ := s.view
  have p0 : position y.1 0 = ⟨0, 0, 0⟩ := by rw [hv]; rfl
  refine on_open one_ok hR rfl rfl rfl (by simp [both, Listing.items]) s (by simp [both]) (by rw [p0]; exact pass.1) ?_
  have named : W₁.desk.named = W.desk.named := s.desk.1
  have kept : W₁.desk.book.lists 0 0 = some ⟨y.1, [c], 1⟩ := (congrFun s.list 0).trans (update_self ..)
  have sn : W₁.seen 0 0 = some ⟨y.1, [c], 1⟩ := (congrFun s.seen 0).trans (update_self ..)
  rw [show acceptOf G ∅ W.desk (position y.1 0).kit 0 = acceptOf G ∅ W₁.desk (position y.1 0).kit 0 by simp only [acceptOf, Desk.at', named]]
  refine on_show (o := ⟨y.1, [c], 1⟩) (s.desk.2.1.trans h.keyed) kept one_pos ?_
  have m : W₁.desk.book.mark 0 = _ := s.marks
  have t : W₁.desk.book.took = _ := s.desk.2.2
  refine ends_then (on_serve (l := rest msg) one_ok hR rfl hc (s.desk.2.1.trans h.keyed) rfl (by simp [rest]) (allows three _) (by
    simp [rest, both, Listing.items, reclaimed, Book.leave, Book.setMarks, Book.In, m, t, h.marks, h.took, number, hv, release])) fun y' F₂ W₂ V₂ s' => ?_
  obtain ⟨D', hv'⟩ := s'.view
  have q0 : position y'.1 0 = ⟨1, 0, 1⟩ := by rw [hv']; rfl
  have same : Same V V₁ := s.same
  refine on_open one_ok hR rfl rfl rfl (by simp [rest, Listing.items]) s' (by simp [rest])
    (by rw [q0]; simpa only [Vault.Passes, same.1, same.2.1] using pass.2) (ends_pure ⟨?_, same.trans s'.same, ?_, ?_, y.1, ?_, by rw [hv]; rfl⟩)
  · have named' : W₂.desk.named = W₁.desk.named := s'.desk.1
    rw [q0]
    exact Prod.ext (by simp only [acceptOf, Desk.at', named']) (by simp only [answer, same.1])
  · rw [s'.holds]; exact .inr (s.holds ▸ Set.mem_insert ..)
  · rw [s'.list]; simp [rest, reclaimed, Book.leave]
  · rw [s'.seen]; simpa [rest] using sn

/-- **Played: (Z2) on a position whose body was not sent.** One holder signs alone, and the message has the challenge `c`. With the test on the position dropped,
after each run of two batches whose two tests pass, each run of `unsent` gives `c s₁`, and some run has both tests pass. With all rules kept the last request
is refused. The position was not masked in the first list, so its challenge there is 0, and the answer in (Z2) is `μ`. -/
theorem sentBody_played (ok : X.Fine ∅ ∅ ε) (three : Threes X) (hk : KeyTest key.2) (hc : Steady G.H key msg c) :
    let stock (r : Rules X) := (fixed G.all (runBy r ∅ ∅ 2 key (stockUp 0 (fun _ => ∅) 2) ({}, {}, {}))).support
    let after (r : Rules X) (s : X.State) := (fixed G.all (runBy r ∅ ∅ 2 key (unsent msg) s)).support
    (∀ s ∈ stock { sentBody := False }, Pass key s.2.2.2 c → ∀ y ∈ after { sentBody := False } s.2, y.1 = some (modq (scale c key.2.1))) ∧
    (∃ s ∈ stock { sentBody := False }, Pass key s.2.2.2 c) ∧ ∀ s ∈ stock {}, Pass key s.2.2.2 c → ∀ y ∈ after {} s.2, y.1 = none := by
  refine ⟨fun s hs pass => ?_, ?_, fun s hs pass => ?_⟩
  · refine ends_then (P := fun z _ => z = some (modq (scale c key.2.1))) (twoLists_ends ok three hc (stockUp_ends ok three (by simp) hk (by simp) le_rfl s hs) pass)
      fun b _ W V ⟨e, same, held, gone, v, sn, at1⟩ => ?_
    refine late_gives trivial (places_gives (i := 1) sn ⟨held, False.elim⟩ (fun _ => by rw [e]; exact congrArg (acceptOf G ∅ W.desk · 0) (congrArg (·.kit) at1).symm)
      (show_ended gone)) (ends_pure ?_)
    have same : Same s.2.2.2 V := same
    rw [placesAt_alone one_pos, e]
    have zero : modq (scale (0 : Chal) key.2.1) = 0 := funext fun _ => by simp [modq, scale, ringMul]
    simp [answer, at1, same.1, zero]
  · obtain ⟨k, x, a, b, top⟩ := sure_items (few 0) key
    obtain ⟨y, hy, e⟩ := stockUp_reaches (r := { sentBody := False }) (G := G) (j := 0) (K := fun _ => ∅) (m := 2) ok three (by simp) hk (by simp) le_rfl
      (ks := fun _ => k) (xs := fun _ => x) fun _ => ⟨a, b⟩
    exact ⟨y, hy, top_passes (by rw [(e 0 two_pos).1, top]) _, top_passes (by rw [(e 1 one_lt_two).1, top]) _⟩
  · refine ends_then (P := fun z _ => z = none) (twoLists_ends ok three hc (stockUp_ends ok three (by simp) hk (by simp) le_rfl s hs) pass)
      fun b _ W V ⟨_, _, _, _, v, sn, _⟩ => ?_
    exact late_gives trivial (places_refused sn (.inl ⟨trivial, le_rfl⟩)) (ends_pure rfl)

end RobustTables.Witness.Controls.Bare
