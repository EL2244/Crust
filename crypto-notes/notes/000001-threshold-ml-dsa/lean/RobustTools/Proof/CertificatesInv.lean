import RobustTools.Statement.Certificates
import RobustTools.Proof.Keys
import Common.Tools.Law
/-! Under logged signatures each signed text is true of an item that an honest holder has hashed. -/
noncomputable section
namespace RobustTools.Proof.Signed
open Finset Function Classical Common Judging
open Adaptive.Records (Scheme)
variable {N f : ℕ} {J : Judging N f} {Γ : Scheme} {G : Type} {RG : G → Type} {E : Env G RG}

/-- Two items of the list have one name and one digest. -/
def Clash (l : List (J.Kid × J.Item × J.Dg)) : Prop := ∃ κ x x' g, x ≠ x' ∧ (κ, x, g) ∈ l ∧ (κ, x', g) ∈ l
theorem Clash.mono {l l' : List (J.Kid × J.Item × J.Dg)} (h : Clash l) (e : l ⊆ l') : Clash l' :=
  let ⟨κ, x, x', g, a, b, c⟩ := h; ⟨κ, x, x', g, a, e b, e c⟩
theorem same {l : List (J.Kid × J.Item × J.Dg)} (h : ¬ Clash l) {κ x x' g} (a : (κ, x, g) ∈ l) (b : (κ, x', g) ∈ l) : x = x' :=
  by_contra fun ne => h ⟨κ, x, x', g, ne, a, b⟩

/-- The item has been hashed under this name to this digest, and `ω` is stored under the name. -/
def Stands (s : J.State) (x : J.Item) (κ : J.Kid) (g : J.Dg) (ω : J.World) : Prop := (κ, x, g) ∈ s.seen ∧ s.store κ = some ω
/-- The text says what honest code computes. -/
def Truthful (s : J.State) : J.Said → Prop
  | .summary κ j g => ∃ x ω, Stands s (.inl x) κ g ω ∧ (κ, x) ∈ s.vouched ∧ ω.value x g j = 0
  | .value κ l g v => ∃ x ω, Stands s (.inl x) κ g ω ∧ v = ω.value x g l
  | .claim κ m g v => ∃ d ω, Stands s (.inr d) κ g ω ∧ m ∈ J.members d ∧ v = J.read d (ω.key d m)
  | .point κ l g y => ∃ d ω, Stands s (.inr d) κ g ω ∧ y = ω.point d l
  | .other .. => True
/-- The second state holds all that the first holds. -/
structure Grows (s s' : J.State) : Prop where
  seen : s.seen ⊆ s'.seen
  vouched : s.vouched ⊆ s'.vouched
  store : ∀ κ ω, s.store κ = some ω → s'.store κ = some ω
theorem Stands.mono {s s' : J.State} (g : Grows s s') {x κ d ω} (h : Stands s x κ d ω) : Stands s' x κ d ω :=
  ⟨g.seen h.1, g.store _ _ h.2⟩
theorem Truthful.mono {s s' : J.State} (g : Grows s s') : ∀ {x}, Truthful s x → Truthful s' x
  | .summary .., ⟨x, ω, a, b, c⟩ => ⟨x, ω, a.mono g, g.vouched b, c⟩
  | .value .., ⟨x, ω, a, b⟩ | .claim .., ⟨x, ω, a, b⟩ | .point .., ⟨x, ω, a, b⟩ => ⟨x, ω, a.mono g, b⟩
  | .other .., _ => trivial

theorem Grows.sound {s s' : J.State} (g : Grows s s') {κ} (h : s'.Sound κ) : s.Sound κ := fun ω k => h ω (g.store κ ω k)

structure Inv (s : J.State) (b : Γ.Book N) : Prop where
  shown : ∀ j ∈ b.shown, j ∈ J.corrupt
  signed : ∀ y ∈ b.signed, ∃ x, y.2 = J.code x ∧ Truthful s x
  fallen : ∀ κ, s.Sound κ → s.fallen κ → Clash s.seen

/-- The service beside the environment, as a host. -/
def host (Γ : Scheme) (N : ℕ) (logs : Prop) (E : Env G RG) (x : G ⊕ Γ.Call N) (u : Γ.Book N × E.σ) :
    PMF (Two RG (Scheme.Call.Reply Γ N) x × Γ.Book N × E.σ) := (Γ.beside N logs E).answer x u
/-- The logged service. -/
abbrev logged (Γ : Scheme) (N : ℕ) (E : Env G RG) := host Γ N True E

theorem mem_service {x : Γ.Call N} {u r} (h : r ∈ (lawWith (logged Γ N E) (service (RG := RG) x) u).support) :
    ∃ y ∈ (lawWith E.answer (Scheme.serve True x u.1) u.2).support, (y.1.1, y.1.2, y.2) = r := by
  exact (PMF.mem_support_map_iff ..).1 ((lawWith_call (h := logged Γ N E) (.inr x) u).symm ▸ h : r ∈ (logged Γ N E (.inr x) u).support)
theorem mem_signs {l x u r} (h : r ∈ (lawWith (logged Γ N E) (signs (J := J) (RG := RG) l x) u).support) :
    r.2.1 = { u.1 with signed := (l, J.code x) :: u.1.signed } := by
  obtain ⟨y, hy, rfl⟩ := mem_service h
  obtain ⟨z, -, rfl⟩ := mem_lawWith_map.1 hy
  rfl
theorem mem_checks {l x σ u r} (h : r ∈ (lawWith (logged Γ N E) (checks (J := J) (RG := RG) l x σ) u).support) :
    r.2 = u ∧ (r.1 → l ∉ u.1.shown → (l, J.code x) ∈ u.1.signed) := by
  obtain ⟨y, hy, rfl⟩ := mem_service h
  obtain rfl := mem_lawWith_pure.1 hy
  exact ⟨rfl, fun k no => by_contra fun c => k.2 ⟨trivial, k.1, no, c⟩⟩

theorem mem_digest {logs} (hash : J.Item → Prog G RG J.Dg) {x u r}
    (h : r ∈ (lawWith (host Γ N logs E) (Judging.digest hash x) u).support) :
    r.2.1 = u.1 := by
  unfold Judging.digest at h
  generalize hash x = p at h
  induction p generalizing u with
  | ret a => rw [mem_lawWith_pure.1 h]
  | draw l k ih => obtain ⟨b, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h; exact ih b h
  | ask y k ih =>
    obtain ⟨z, hz, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain ⟨o, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hz
    exact ih o.1 (u := (u.1, o.2)) h

variable (ok : J.Ok) (hash : J.Item → Prog G RG J.Dg) {s : J.State} {b : Γ.Book N}
include ok in
/-- A text that passes under the key of an honest holder is true. -/
theorem Inv.passes (i : Inv s b) {l : Fin N} {x : J.Said} (hl : l ∉ J.corrupt) (h : l ∉ b.shown → (l, J.code x) ∈ b.signed) :
    Truthful s x := by
  obtain ⟨x', e, t⟩ := i.signed _ (h fun k => hl (i.shown l k))
  exact ok.2 e ▸ t

/-- A signature on a true text keeps the invariant. -/
theorem Inv.sign (i : Inv s b) {s' : J.State} (g : Grows s s') (fallen : ∀ κ, s'.Sound κ → s'.fallen κ → Clash s'.seen)
    {l x} (t : Truthful s' x) : Inv s' { b with signed := (l, J.code x) :: b.signed } where
  shown := i.shown
  signed y hy := by
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨x, rfl, t⟩
    · obtain ⟨x', a, c⟩ := i.signed y hy
      exact ⟨x', a, c.mono g⟩
  fallen := fallen

theorem grows_seen (x : J.Kid × J.Item × J.Dg) (v : List (J.Kid × J.Summary)) (hv : s.vouched ⊆ v) (p : J.Kid → Prop) :
    Grows s { s with seen := x :: s.seen, vouched := v, fallen := p } := ⟨List.subset_cons_self .., hv, fun _ _ h => h⟩

include ok in
/-- Each act of the parties keeps the invariant. -/
theorem step (x : G ⊕ J.Act Γ) (s : J.State) (u : Γ.Book N × E.σ) (i : Inv s u.1) :
    ∀ r ∈ (lawWith (logged Γ N E) (parties hash x s) u).support, Inv r.1.2 r.2.1 := by
  intro r hr
  have old (x : J.Kid × J.Item × J.Dg) (κ) (so : s.Sound κ) (k : s.fallen κ) : Clash (x :: s.seen) :=
    (i.fallen κ so k).mono (List.subset_cons_self ..)
  rcases x with y | _ | j | ⟨κ, ω⟩ | ⟨κ, x⟩ | ⟨κ, l, x, σ⟩ | ⟨κ, m, d⟩ | ⟨κ, l, d, a, a'⟩ | ⟨κ, l, x⟩ <;> simp only [parties] at hr
  · obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hr
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ((lawWith_call (h := logged Γ N E) (.inl y) u).symm ▸ hz :
      z ∈ (logged Γ N E (.inl y) u).support)
    exact i
  · obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hr
    obtain ⟨y, hy, rfl⟩ := mem_service hz
    obtain rfl := mem_lawWith_pure.1 hy
    exact i
  · split_ifs at hr with h
    · obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hr
      obtain ⟨y, hy, rfl⟩ := mem_service hz
      obtain rfl := mem_lawWith_pure.1 hy
      exact ⟨fun j' k => k.elim (fun e => e ▸ h) (i.shown j'), i.signed, i.fallen⟩
    · obtain rfl := mem_lawWith_pure.1 hr; exact i
  · obtain rfl := mem_lawWith_pure.1 hr
    split_ifs with h
    · have g : Grows s { s with store := update s.store κ (some ω) } := ⟨fun _ h => h, fun _ h => h, fun κ' ω' e => by
        have : κ' ≠ κ := fun k => by rw [k, h] at e; cases e
        simpa [update_of_ne this] using e⟩
      exact ⟨i.shown, fun y hy => (i.signed y hy).imp fun _ k => ⟨k.1, k.2.mono g⟩, fun κ so => i.fallen κ (g.sound so)⟩
    · exact i
  · obtain ⟨⟨g, u'⟩, hg, hr⟩ := mem_lawWith_seq.1 hr
    replace i : Inv s u'.1 := (mem_digest hash hg).symm ▸ i
    dsimp only at hr
    split_ifs at hr with h
    · obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hr
      obtain ⟨ω, hω, z0⟩ := h.2
      rw [mem_signs hz]
      exact i.sign (grows_seen _ _ (List.subset_cons_self ..) _) (old _) ⟨x, ω, ⟨List.mem_cons_self, hω⟩, List.mem_cons_self, z0⟩
    · obtain rfl := mem_lawWith_pure.1 hr; exact i
  · rcases hω : s.store κ with _ | ω <;> rw [hω] at hr
    · obtain rfl := mem_lawWith_pure.1 hr; exact i
    obtain ⟨⟨g, u'⟩, hg, hr⟩ := mem_lawWith_seq.1 hr
    replace i : Inv s u'.1 := (mem_digest hash hg).symm ▸ i
    obtain ⟨c, hc, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨e, pass⟩ := mem_checks hc
    rw [e] at hr
    split_ifs at hr with h
    · obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hr
      rw [mem_signs hz]
      refine i.sign (grows_seen _ _ (fun _ h => h) _) (fun κ' so k => k.elim (old _ κ' so) fun ⟨_, k⟩ => ?_)
        ⟨x, ω, ⟨List.mem_cons_self, hω⟩, rfl⟩
      obtain ⟨x', ω', t, v, -⟩ := i.passes ok k.1 (pass h.2)
      exact ⟨κ, _, _, g, fun e => k.2 (by cases e; exact v), List.mem_cons_self, List.mem_cons_of_mem _ t.1⟩
    · obtain rfl := mem_lawWith_pure.1 hr; exact i
  · rcases hω : s.store κ with _ | ω <;> rw [hω] at hr
    · obtain rfl := mem_lawWith_pure.1 hr; exact i
    obtain ⟨⟨g, u'⟩, hg, hr⟩ := mem_lawWith_seq.1 hr
    replace i : Inv s u'.1 := (mem_digest hash hg).symm ▸ i
    dsimp only at hr
    split_ifs at hr with h
    · obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hr
      rw [mem_signs hz]
      exact i.sign (grows_seen _ _ (fun _ h => h) _) (old _) ⟨d, ω, ⟨List.mem_cons_self, hω⟩, (mem_sdiff.1 h).1, rfl⟩
    · obtain rfl := mem_lawWith_pure.1 hr; exact i
  · rcases hω : s.store κ with _ | ω <;> rw [hω] at hr
    · obtain rfl := mem_lawWith_pure.1 hr; exact i
    obtain ⟨⟨g, u'⟩, hg, hr⟩ := mem_lawWith_seq.1 hr
    replace i : Inv s u'.1 := (mem_digest hash hg).symm ▸ i
    obtain ⟨c, hc, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨e, pass⟩ := mem_checks hc
    rw [e] at hr
    obtain ⟨c', hc', hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨e, pass'⟩ := mem_checks hc'
    rw [e] at hr
    split_ifs at hr with h
    · obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hr
      obtain ⟨-, ha, ha', -, ne, p, p'⟩ := h
      rw [mem_signs hz]
      refine i.sign (grows_seen _ _ (fun _ h => h) _) (fun κ' so k => k.elim (old _ κ' so) fun both => by_contra fun no => ne ?_)
        ⟨d, ω, ⟨List.mem_cons_self, hω⟩, rfl⟩
      obtain ⟨rfl, apart⟩ := both
      have value {m v} (hm : m ∈ J.members d) (t : Truthful s (.claim κ' m g v)) : v = J.read d ((so ω hω).2 d).choose := by
        obtain ⟨d', ω', t, -, rfl⟩ := t
        obtain rfl := Sum.inr.inj (same no (List.mem_cons_of_mem _ t.1) List.mem_cons_self)
        obtain rfl := Option.some.inj (t.2.symm.trans hω)
        rw [((so _ hω).2 _).choose_spec.2 m (mem_sdiff.2 ⟨hm, disjoint_left.1 apart hm⟩)]
      rw [value ha (i.passes ok (disjoint_left.1 apart ha) (pass p)), value ha' (i.passes ok (disjoint_left.1 apart ha') (pass' p'))]
    · obtain rfl := mem_lawWith_pure.1 hr; exact i
  · obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hr
    rw [mem_signs hz]
    exact i.sign ⟨fun _ h => h, fun _ h => h, fun _ _ h => h⟩ i.fallen trivial

end RobustTools.Proof.Signed
