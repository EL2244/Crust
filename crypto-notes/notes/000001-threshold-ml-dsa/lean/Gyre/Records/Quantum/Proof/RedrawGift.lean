import Gyre.Records.Quantum.Proof.RedrawMove
import Gyre.Records.Quantum.Proof.Facts
import Gyre.Reshare.Proof.Program
/-! # A note changes no gift that has been read

A gift in the table of honest code is read by its giver, or by a newcomer. The newcomer reads it after an honest giver has sent it, or for a corrupt
giver, whose number in the old record is no honest party's. So a new note meets no gift that was drawn before. -/
noncomputable section
namespace Gyre.Records.Typed.Lifted.Redraw
open Common Gyre.Circuit Classical Finset Function
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay)
open Gyre.Engine (Valid)
open scoped BigOperators ENNReal
variable {p : Setup} {π : Primitives} {z : Seeds p.N π} {ν : ℕ → Digest} {inlaid : Prop} {enc : Use × Digest → Bytes}
  {mat : Rho → Vec 6 Fq → List Fq} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {m m' : Mem p π} {l l' : Log p π} {s s' : State p π}
  {U U' : Part p π} {T : Table p π}

/-- The ciphertext is a link to an honest newcomer of the giver at the address. -/
def Aimed (z : Seeds p.N π) (s : State p π) (a : Address) (ct : π.kem.CT) : Prop :=
  ∃ x, DealerAt s a x ∧ (∃ name n, x.duty.job = .reshare name n) ∧ ∃ j ∈ x.duty.next.com.members, j ∉ p.C ∧ Links z ct (x.duty.next.keys j)
/-- Dealers keep their addresses and tasks, a last vector stays sent, and link keys stay. -/
def Onward (s s' : State p π) : Prop :=
  (∀ a x, DealerAt s a x → ∃ y, DealerAt s' a y ∧ y.duty = x.duty ∧ (Told x → Told y)) ∧ s.seeds <+: s'.seeds
theorem Same.onward (h : Same s s') : Onward s s' := ⟨fun _ x d =>
  let ⟨n, hn⟩ := List.getElem?_of_mem d.1.1; let ⟨y, hy, k⟩ := h.keep n x hn
  ⟨y, k.dealer (List.mem_of_getElem? hy) d, k.2.2⟩, h.seeds⟩
theorem onward_deal {n : ℕ} {x y : Proc p π} (hx : s.procs[n]? = some x) (hb : x.batch = none) : Onward s { s with procs := s.procs.set n y } := by
  refine ⟨fun a w d => ⟨w, ⟨⟨?_, d.1.2⟩, d.2⟩, rfl, id⟩, List.prefix_rfl⟩
  obtain ⟨k, hk⟩ := List.getElem?_of_mem d.1.1
  refine List.mem_of_getElem? ((List.getElem?_set_ne fun e => ?_).trans hk)
  subst e; cases hx.symm.trans hk
  have := d.1.2.2
  rw [hb] at this; cases this
theorem HasGiven.on {a} (h : HasGiven s a) (o : Onward s s') : HasGiven s' a :=
  let ⟨x, d, j, t⟩ := h; let ⟨y, d', e, k⟩ := o.1 a x d; ⟨y, d', e ▸ j, k t⟩
theorem Aimed.on {a ct} (h : Aimed z s a ct) (o : Onward s s') : Aimed z s' a ct :=
  let ⟨x, d, j⟩ := h; let ⟨y, d', e, _⟩ := o.1 a x d; ⟨y, d', e ▸ j⟩
/-- A process of a resharing that has sent its vector has no further vector to send. -/
theorem told_once {x : Proc p π} {name cs v k} (hj : x.duty.job = .reshare name cs) (ht : Told x) : (place Γ H E x).1 ≠ .tell v k := fun hp => by
  obtain ⟨W, hW, h4⟩ := ht
  unfold place at hp
  rw [Option.mem_def.1 hW] at hp
  split at hp
  swap; · cases hp
  rename_i V' b e _
  cases e
  simp only [Proc.plan, Duty.kind, hj, Reshare.program_reshare] at hp
  split at hp
  · rcases Reshare.moveRest_run _ W.rest with h | h | h | h
    · rw [h.1] at h4; simp at h4
    · rw [h.1] at h4; simp at h4
    · rw [h.1] at h4; simp at h4
    · rw [h.2.2.2] at hp; cases hp
  · rw [Plan.stop_run] at hp; cases hp
/-- With no touch, a slot finds a hidden key only for a link to that slot. -/
theorem link_of_secret {b : Book p.N π} (ht : ¬ Touch z b) {a : Slot π} {ct} (h : secret z ct = some (opensAt z a ct)) : ∃ t, (z.link t a).1 = ct := by
  have of {a : Slot π} {K} (h : uniformKey True z a ct = some K) : ∃ t, (z.link t a).1 = ct := by
    obtain ⟨t, ht, -⟩ := Option.map_eq_some_iff.1 h
    exact ⟨t, by simpa using List.find?_some ht⟩
  cases e : uniformKey True z a ct with
  | some K => exact of e
  | none =>
    obtain ⟨a', -, h'⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨t, rfl⟩ := of h'
    refine (ht (.inr ⟨t, a', a, ?_, ?_⟩)).elim
    · rintro rfl; rw [e] at h'; cases h'
    · rw [h, opensAt, e]; rfl
theorem shareOf_ne {x : Proc p π} {v j ct} (h : shareOf z x v j ct ≠ 0) :
    ∃ i ∈ x.duty.next.com.members, i ∉ p.C ∧ Links z ct (x.duty.next.keys i) := by
  unfold shareOf byNumber at h
  rcases e : (List.finRange p.N).find? fun l => l ∈ x.duty.next.com.members ∧ num x.duty.next.com l = j with _ | i
  · rw [e] at h; exact (h rfl).elim
  · have : i ∈ x.duty.next.com.members ∧ num x.duty.next.com i = j := by simpa using List.find?_some e
    rw [e] at h
    refine ⟨i, this.1, by_contra fun n => h (funext fun k => if_neg n)⟩

variable [Inhabited π.kem.EK]
/-- The ciphertext is a link to a newcomer, and `k` is the number of a corrupt member in the old record of that newcomer. -/
def Foreign (z : Seeds p.N π) (σ : Drawn p π) (l : Log p π) (ct : π.kem.CT) (k : ℕ) : Prop :=
  ∃ (t : Tag π.seats) (b : Slot π) (y : _) (c who : Record p π) (u : Digest) (i : Party p), (z.link t b).1 = ct ∧ σ[b.val]? = some y ∧
    (.purpose c.label c.origin c.parent c.f c.T c.ids, y.2.1) ∈ l ∧ (.purpose who.label who.origin who.parent who.f who.T who.ids, u) ∈ l ∧
    (.record u who.links, c.parent) ∈ l ∧ Seated z.public who ∧ i ∈ who.com.members ∧ i ∈ p.C ∧ num who.com i = k
theorem Foreign.on {ct k} (h : Foreign z s.seeds l ct k) (o : Onward s s') (e : l ⊆ l') : Foreign z s'.seeds l' ct k := by
  obtain ⟨t, b, y, c, who, u, i, h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  obtain ⟨r, hr⟩ := o.2
  exact ⟨t, b, y, c, who, u, i, h₁, by rw [← hr, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h₂).1]; exact h₂, e h₃, e h₄, e h₅, h₆⟩
theorem Foreign.not_aimed (S : Sound T z ν inlaid enc m l) (hc : ¬ Clash l) (hz : Apart z) {a : Address} {ct}
    (h : Foreign z m.state.seeds l ct a.2) : ¬ Aimed z m.state a ct := by
  rintro ⟨x, d, ⟨name, cs, hj⟩, j, hm, hC, t', b', k₁, k₂⟩
  obtain ⟨t, b, y, c, who, u, i, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := h
  obtain ⟨n, -, F⟩ := S.fine d.1.1
  obtain ⟨u', e, N, ho⟩ := F.newcomers name hj j hm hC
  obtain ⟨b'', hb, k₃⟩ := S.entry ho
  cases hz.1 (k₃.trans k₁.symm)
  cases hz.2 _ _ _ _ (h₁.trans k₂.symm)
  cases h₂.symm.trans hb
  have par : x.duty.committee = c.parent := (F.task.reshare hj).2.2.2.symm.trans (N.com_eq hc h₃).2
  obtain ⟨rfl, -⟩ := record_eq hc h₆ F.task.who.seated h₄ h₅ F.task.who.purpose (par ▸ F.task.who.record)
  exact F.honest.1 (F.num_inj h₇ F.member (h₉.trans d.2.symm) ▸ h₈)
/-- Each gift in the table was read by its giver or after it, or for a corrupt giver, and each note lies at a link to an honest newcomer. -/
structure Past (z : Seeds p.N π) (s : State p π) (gf : Address → ℕ → π.kem.CT → Vec 5 Fq) (l : Log p π) (U : Part p π) : Prop where
  read : ∀ K ct sid V i j, U (PG K ct sid V i j) ≠ none → HasGiven s (sid, i) ∨ Foreign z s.seeds l ct i
  noted : ∀ a j ct, gf a j ct ≠ 0 → Aimed z s a ct
theorem Past.on {gf} (h : Past z s gf l U) (o : Onward s s') (e : l ⊆ l')
    (k : ∀ K ct sid V i j, U' (PG K ct sid V i j) ≠ none → U (PG K ct sid V i j) ≠ none ∨ HasGiven s' (sid, i) ∨ Foreign z s'.seeds l' ct i) :
    Past z s' gf l' U' :=
  ⟨fun K ct sid V i j q => (k K ct sid V i j q).elim (fun q => (h.read K ct sid V i j q).imp (·.on o) (·.on o e)) id,
    fun a j ct q => (h.noted a j ct q).on o⟩
/-- A new note leaves the gifts that were read. -/
theorem Past.note (S : Sound T z ν inlaid enc m l) (hν : Nonces p ν) (hc : ¬ Clash l) (hz : Apart z) {gf} (h : Past z m.state gf l U) (mv : Move p π) :
    Past z m.state (noteOf z Γ H E m.state gf mv) l U ∧
      ∀ K ct sid V i j, U (PG K ct sid V i j) ≠ none → noteOf z Γ H E m.state gf mv (sid, i) j ct = gf (sid, i) j ct := by
  rcases noteOf_cases z Γ H E m.state gf mv with e | ⟨x, hx, v, k, name, cs, b, h₁, h₂, h₃, e⟩ <;> rw [e]
  · exact ⟨h, fun _ _ _ _ _ _ _ => rfl⟩
  have d : DealerAt m.state (b.sid, x.num x.party) x := ⟨.own hx h₃, rfl⟩
  have aim {j ct} (q : shareOf z x v j ct ≠ 0) : Aimed z m.state (b.sid, x.num x.party) ct := ⟨x, d, ⟨name, cs, h₂⟩, shareOf_ne q⟩
  refine ⟨⟨h.read, fun a j ct q => ?_⟩, fun K ct sid V i j q => ?_⟩
  · by_cases c : a = (b.sid, x.num x.party)
    · subst c; rw [update_self] at q; exact aim q
    · rw [update_of_ne c] at q; exact h.noted a j ct q
  · by_cases c : (sid, i) = (b.sid, x.num x.party)
    swap; · rw [update_of_ne c]
    cases c
    rw [update_self]
    rcases h.read _ _ _ _ _ _ q with ⟨y, d', -, t⟩ | f
    · cases S.dealerAt_eq hν hc d d'
      exact (told_once h₂ t h₁).elim
    · have no := Foreign.not_aimed S hc hz (a := (b.sid, x.num x.party)) f
      rw [by_contra fun n => no (aim n), by_contra fun n => no (h.noted _ j ct n)]

omit [Inhabited π.kem.EK] in
/-- A run whose reads of gifts at hidden keys meet `Q` draws only such gifts. -/
theorem gives_run {α : Type} {Q : π.kem.CT → Digest → ℕ → Prop} {c : Code p π α}
    (h : Path (fun x => ∀ K ct sid V i j, x = .inr (.give K ct sid V i j) → secret z ct = some K → Q ct sid i)
      (fun x r => ∀ a ct, x = .inl (.decaps a ct) → HEq r (opensAt z a ct)) (fun _ => True) c) (u) :
    ∀ r ∈ (lawWith (under (ro law₂) (hostL z ν inlaid m)) c u).support, ∀ K ct sid V i j,
      r.2.2 (PG K ct sid V i j) ≠ none → u.2 (PG K ct sid V i j) ≠ none ∨ Q ct sid i := fun r hr =>
  (Path.holds (Inv := fun w : (Book p.N π × Log p π) × Part p π => ∀ K ct sid V i j,
      w.2 (PG K ct sid V i j) ≠ none → u.2 (PG K ct sid V i j) ≠ none ∨ Q ct sid i) (fun x w ok hw y hy => by
    have c := hostL_cases z ν inlaid m x w y hy
    rcases x with x | x
    · refine ⟨fun a ct e => ?_, by rw [c.2.2]; exact hw⟩
      cases e; exact heq_of_eq c.1.2
    · refine ⟨nofun, fun K ct sid V i j e => ?_⟩
      refine (Path.fills law₂ (look_gives z ν True inlaid m x) _ _ c.2 _ e).elim (hw _ _ _ _ _ _) fun q => .inr ?_
      exact ok _ _ _ _ _ _ (congrArg _ (q _ _ _ _ _ _ rfl).1) (q _ _ _ _ _ _ rfl).2.2) h (fun _ _ _ _ _ _ => .inl) r hr).2
/-- The gifts that a newcomer draws. -/
theorem receive_run (he : Injective enc) (hz : Apart z) (ht : ¬ Touch z m.book) (hS : ∀ T, Extends T U → Sound T z ν inlaid enc m l)
    (j who key c links sid V gifts cs) :
    ∀ r ∈ (lawWith (under (ro law₂) (hostL z ν inlaid m)) (drive enc mat Γ H E z.public (.receive j who key c links sid V gifts cs) m.state)
      ((m.book, l), U)).support, ¬ Clash r.2.1.2 → ∀ K ct sid V i j, r.2.2 (PG K ct sid V i j) ≠ none →
        U (PG K ct sid V i j) ≠ none ∨ HasGiven m.state (sid, i) ∨ Foreign z m.state.seeds r.2.1.2 ct i := by
  intro r hr hc K ct sid' V' i j' e
  unfold drive at hr
  obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
  have grow := run_grows z ν inlaid m _ _ r hr
  have hy' : (((y.1, y.2.1.2), y.2.1.1), y.2.2) ∈ (lawWith (ro law₂) (inside z ν inlaid m (logged (welcome enc m.state.seeds
      (m.state.disk.map (·.1)) j (who.seated z.public) key (c.seated z.public) links sid V gifts cs) l)) U).support := by
    rw [lawWith_inside]; exact (PMF.mem_support_map_iff ..).2 ⟨y, hy, rfl⟩
  obtain ⟨T, hT⟩ := exists_extends law₂ y.2.2
  have up := lazy_grows law₂ _ U _ hy'
  have S := hS T (hT.of_grows up)
  obtain ⟨l₁, e₁, af⟩ := gives_welcome (T := T) (z := z) (ν := ν) (inlaid := inlaid) (m := m) (b := m.book) enc m.state.seeds
    (m.state.disk.map (·.1)) j (who.seated z.public) key (c.seated z.public) links sid V gifts cs l
  obtain ⟨e₂, e₃⟩ := lazy_leaves law₂ (P := fun r => r.1.1 = welcomeV T z enc m.book m.state.seeds (m.state.disk.map (·.1)) j
    (who.seated z.public) key (c.seated z.public) links sid V gifts cs ∧ r.1.2 = l₁) _ U _ hy' T hT (by
      show Leaves _ (onT T _)
      rw [onT_inside, e₁]; exact ⟨rfl, rfl⟩)
  dsimp only at e₂ e₃
  subst e₃
  have hc₁ : ¬ Clash y.2.1.2 := fun q => hc (q.suffix grow)
  refine (gives_run (Q := fun ct sid i => HasGiven m.state (sid, i) ∨ Foreign z m.state.seeds y.2.1.2 ct i) ?_ _ r hr _ _ _ _ _ _ e).elim
    (fun q => .inl ((once_run (post := fun _ _ => False) (.plain (pq_welcome ..)) _ y hy _ _ _ _ _ _ q).resolve_right id))
    fun q => .inr (q.imp id (·.on (Same.refl _).onward grow.subset))
  split
  swap; · trivial
  rename_i a ha
  rw [ha] at e₂
  rw [← e₂] at af
  replace af : After T l y.2.1.2 _ := af
  obtain ⟨-, -, -, -, par, N, -, hs, -, -, mem, -⟩ := S.arrival he af hc₁ (seated_sheet ..) subset_rfl e₂.symm
  refine (Path.each' fun i => ?_).bind fun _ _ => ?_
  · cases hg : a.gifts i with
    | none => trivial
    | some g =>
      refine ⟨nofun, fun K hK => ⟨fun _ _ _ _ _ _ e q => ?_, fun _ _ => trivial⟩⟩
      cases e; cases eq_of_heq (hK _ _ rfl)
      by_cases hi : i ∈ p.C
      · obtain ⟨t, ht⟩ := link_of_secret ht q
        exact .inr ⟨t, a.slot, _, c.seated z.public, who.seated z.public, _, i, ht, hs, N.purpose,
          af.2.1 _ (.inl (.inl (.inl (.inl (.inl rfl))))), by rw [par]; exact af.2.1 _ (.inl (.inl (.inl (.inl (.inr rfl))))),
          seated_sheet .., mem i (by rw [hg]; rfl), hi, rfl⟩
      · obtain ⟨x, D, hj, hw, -, -, -, -, -, G, -⟩ := S.giver he af hc₁ (seated_sheet ..) (seated_sheet ..) subset_rfl e₂.symm hz hi hg
        exact .inl ⟨x, ⟨D.2.1 ▸ D, by rw [Proc.num, hw, D.2.1]⟩, ⟨_, _, hj⟩, G.2.1⟩
  · split
    · exact ⟨nofun, fun _ _ => ⟨nofun, fun _ _ => trivial⟩⟩
    · trivial
omit [Inhabited π.kem.EK] in
theorem sieve_receive (j who key c links sid V gifts cs) : sieve Γ H E m (.receive j who key c links sid V gifts cs) =
    pure (.receive j who key c links sid V gifts cs) := by
  unfold sieve
  repeat' first | rfl | contradiction | split
/-- The gifts that a move other than a dealing draws. -/
theorem other_run (he : Injective enc) (hz : Apart z) (ht : ¬ Touch z m.book) (hS : ∀ T, Extends T U → Sound T z ν inlaid enc m l)
    {mv : Move p π} (hm : NoDeal mv m.state) :
    ∀ r ∈ (lawWith (ro law₂) (inside z ν inlaid { m with gifts := noteOf z Γ H E m.state m.gifts mv }
      (logged (otherCode z enc mat Γ H E mv { m with gifts := noteOf z Γ H E m.state m.gifts mv }) l)) U).support, ¬ Clash r.1.1.2 →
      ∀ K ct sid V i j, r.2 (PG K ct sid V i j) ≠ none →
        U (PG K ct sid V i j) ≠ none ∨ HasGiven r.1.1.1.2 (sid, i) ∨ Foreign z r.1.1.1.2.seeds r.1.1.2 ct i := by
  intro r hr hc K ct sid V i j e
  by_cases h : ∃ j who key c links sid V g cs, mv = .receive j who key c links sid V g cs
  · have o := (inside_post (same_other z enc mat Γ H E (m := { m with gifts := _ }) hm) r hr).1.onward
    obtain ⟨j, who, key, c, links, sid, V, g, cs, rfl⟩ := h
    rw [otherCode, sieve_receive, pure_bind, lawWith_inside] at hr
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact (receive_run he hz ht hS _ _ _ _ _ _ _ _ _ y hy hc _ _ _ _ _ _ e).imp id (.imp (·.on o) (·.on o fun _ => id))
  · refine (once_inside (post := fun a r => HasGiven r.2 a) (.after' (pq_sieve Γ H E _ mv) fun mv' q =>
      once_drive mat Γ H E _ mv' _ (noDeal_sieved hm q) ?_) _ _ r hr _ _ _ _ _ _ e).imp id .inl
    rintro _ _ _ _ _ _ _ _ _ rfl
    rcases q with q | q
    · exact h ⟨_, _, _, _, _, _, _, _, _, q.symm⟩
    · cases q
end Gyre.Records.Typed.Lifted.Redraw
