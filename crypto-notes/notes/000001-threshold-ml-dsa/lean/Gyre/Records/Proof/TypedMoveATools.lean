import Gyre.Records.Proof.TypedTools
/-! # Common parts of the moves that sign, draw or leave the transcript as it is -/
noncomputable section
namespace Gyre.Records.Typed
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick luck toOnline)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open scoped BigOperators ENNReal
set_option linter.unusedSectionVars false
variable {p : Setup} {α β : Type} {π : Primitives} [Inhabited π.kem.CT] [Inhabited π.kem.EK]
variable {mat : Rho → Vec 6 Fq → List Fq} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {g : Tables p π} {z z' : Seeds p.N π}
  {enc : Use × Digest → Bytes} {enc₀ : Records.Text p π.bare → Bytes}
variable {s : State p π} {b : Book p.N π} {r r' : Rec p π} {d : Desk p π} {t : Records.State p π.bare} {b₀ : Book p.N π.bare}

theorem law1_bind (c : Code p π α) (k : α → Code p π β) (u) : law1 mat Γ H E g z (c >>= k) u = (law1 mat Γ H E g z c u).bind fun r => law1 mat Γ H E g z (k r.1) r.2 := lawWith_seq ..
theorem lawR_then (c : Records.Code p π.bare α) (k : α → Records.Code p π.bare β) (u) :
    lawR g z (c >>= k) u = (lawR g z c u).bind fun r => lawR g z (k r.1) r.2 := lawWith_seq ..
theorem lawR_map (k : α → β) (c : Records.Code p π.bare α) (u) : lawR g z (k <$> c) u = (lawR g z c u).map fun r => (k r.1, r.2) :=
  lawWith_map ..
theorem law1_closed (c : Prog Empty Nil α) (k : α → Code p π β) (u) :
    law1 mat Γ H E g z (closed c >>= k) u = (fixed (fun _ => ()) c).bind fun a => law1 mat Γ H E g z (k a) u := by
  rw [law1_bind, law1, closed_law, PMF.bind_map]; rfl
theorem lawR_closed (c : Prog Empty Nil α) (k : α → Records.Code p π.bare β) (u) :
    lawR g z (closed c >>= k) u = (fixed (fun _ => ()) c).bind fun a => lawR g z (k a) u := by
  rw [lawR_then, lawR, closed_law, PMF.bind_map]; rfl
theorem law1_ask (x : In p π) : law1 mat Γ H E g z (ask x) (b, r) = .pure (val g r.1 x, b, r.next z.public mat Γ H E g x) := lawWith_call ..
theorem law2_ask (F : Fine Γ z z' enc enc₀) (e : d.core = r.1) (x : In p π) (w) :
    law2 Γ H E g z enc₀ (own z' mat Γ H E (ask x)) d w = .pure ((val g r.1 x, { d with core := (r.next z.public mat Γ H E g x).1 }), w) := by
  refine (lawWith_seq _ _ _ _).trans ?_
  rw [lawWith_map, e, F.pub, law2_note, PMF.pure_map, PMF.pure_bind]; rfl
theorem law2_plain {mv o t' b₁} (hc : lawR g z (Records.drive enc₀ Γ H E mv t) b₀ = .pure ((o, t'), b₁)) :
    law2 Γ H E g z enc₀ (plain <$> move mv) d (t, b₀) = .pure ((plain o, d), t', b₁) := by
  rw [law2_map, law2_move, hc, PMF.pure_map, PMF.pure_bind]
theorem alike_bind {γ : Type} (l : PMF γ) {k : γ → PMF ((α × State p π) × Book p.N π × Rec p π)} {k'}
    (h : ∀ a, Coupled (Alike mat Γ H E g z enc enc₀) 1 0 (k a) (k' a)) : Coupled (Alike mat Γ H E g z enc enc₀) 1 0 (l.bind k) (l.bind k') := by
  simpa using (Coupled.refl l).bind (Rel₂ := Alike mat Γ H E g z enc enc₀) (f := k) (f' := k') fun a _ e => e ▸ h a
/-- An honest party signs on both sides. -/
theorem sign_bind (F : Fine Γ z z' enc enc₀) {i m w} (hi : i ∉ p.C) {f : Option π.sig.Sig → Code p π (α × State p π)} {f' : Option π.sig.Sig → Ex p π α}
    (next : ∀ σ, Coupled (Alike mat Γ H E g z enc enc₀) 1 0 (law1 mat Γ H E g z (f σ) ({ b with signed := (i, m) :: b.signed }, r))
      (law2 Γ H E g z enc₀ (f' σ) { d with book := { d.book with signed := (i, m) :: d.book.signed } } w)) :
    Coupled (Alike mat Γ H E g z enc enc₀) 1 0 (law1 mat Γ H E g z (use (.sign i m) >>= f) (b, r)) (law2 Γ H E g z enc₀ (own z' mat Γ H E (use (.sign i m)) >>= f') d w) := by
  rw [law1_bind, law1_sign hi, law2_bind, law2_sign F hi, PMF.bind_map, PMF.bind_map]
  exact alike_bind _ next
/-- The service does not sign for a corrupt party. -/
theorem unsigned_bind {i m w} (hi : i ∈ p.C) {f : Option π.sig.Sig → Code p π (α × State p π)} {f' : Option π.sig.Sig → Ex p π α}
    (next : Coupled (Alike mat Γ H E g z enc enc₀) 1 0 (law1 mat Γ H E g z (f none) (b, r)) (law2 Γ H E g z enc₀ (f' none) d w)) :
    Coupled (Alike mat Γ H E g z enc enc₀) 1 0 (law1 mat Γ H E g z (use (.sign i m) >>= f) (b, r)) (law2 Γ H E g z enc₀ (own z' mat Γ H E (use (.sign i m)) >>= f') d w) := by
  have e₁ : law1 mat Γ H E g z (use (.sign i m)) (b, r) = .pure (none, b, r) := by
    refine (lawWith_call _ _ _).trans ?_
    simp only [host1, svc, service, serveWith, hi, if_true]; exact PMF.pure_map _ _
  have e₂ : law2 Γ H E g z enc₀ (own z' mat Γ H E (use (.sign i m))) d w = .pure ((none, d), w) := by
    refine (lawWith_seq _ _ _ _).trans ?_
    simp only [service, serveWith, hi, if_true, lawWith_map, lawWith_pure, PMF.pure_map, PMF.pure_bind]; rfl
  rw [law1_bind, e₁, law2_bind, e₂, PMF.pure_bind, PMF.pure_bind]
  exact next
theorem next_of {x : Node p π} {a} (e : ev mat Γ H E g z b (hash x) r = (a, r')) : a = g.2 (.hash x) ∧ r' = r.next z.public mat Γ H E g (.hash x) :=
  ⟨(congrArg Prod.fst e).symm, (congrArg Prod.snd e).symm⟩
/-- Both sides hash one node. -/
theorem hash_bind (F : Fine Γ z z' enc enc₀) (h : Rel mat Γ H E g z enc enc₀ s (b, r) d t b₀) (x : Node p π) {f : Digest → Code p π (α × State p π)} {f' : Digest → Ex p π α}
    (next : ∀ a r' d', Logged r' x a → Later r r' → Rel mat Γ H E g z enc enc₀ s (b, r') d' t b₀ → d'.faces = d.faces →
      Coupled (Alike mat Γ H E g z enc enc₀) 1 0 (law1 mat Γ H E g z (f a) (b, r')) (law2 Γ H E g z enc₀ (f' a) d' (t, b₀))) :
    Coupled (Alike mat Γ H E g z enc enc₀) 1 0 (law1 mat Γ H E g z (hash x >>= f) (b, r)) (law2 Γ H E g z enc₀ (own z' mat Γ H E (hash x) >>= f') d (t, b₀)) :=
  public_bind F h (calm_hash x) fun a r' d' e nb L h' q => by
    obtain ⟨rfl, rfl⟩ := next_of e
    exact next _ _ d' (hash_logged F h.good x nb) L h' q
theorem Rel.put (h : Rel mat Γ H E g z enc enc₀ s (b, r) d t b₀) {n x y f} (hf : d.faces[n]? = some f) (T : Twins g z s.seeds s.approved r n x y f)
    (q : shareOf t y = some x.s1) : Rel mat Γ H E g z enc enc₀ { s with procs := s.procs.set n x } (b, r) d { t with procs := t.procs.set n y } b₀ := by
  have := h.set T q
  rwa [set_same hf] at this
theorem claim_get {c : Core p π} {e a y} : c.claim a e = some y ↔ c.get e = some (.claim a y) := by
  unfold Core.claim
  rcases c.get e with _ | m
  · simp
  · cases m <;> simp [and_comm]
theorem stored_eq (h : Rel mat Γ H E g z enc enc₀ s (b, r) d t b₀) {name l} (hl : r.1.label name = some l) (i) :
    t.stored i l = (s.stored i name).map (·.2) := by
  have := h.disk
  unfold Records.State.stored State.stored
  generalize s.disk = u, t.disk = u₀ at this
  induction this with
  | nil => simp
  | @cons a a₀ _ _ k _ ih =>
    have e : a.1.name = name ↔ a₀.2.1 = l := ⟨fun e => by rw [Kept, e, hl] at k; exact (Option.some.inj k.2.1).symm,
      fun e => h.good.wf.inj _ _ (.label l) trivial (e ▸ label_get.1 k.2.1) (label_get.1 hl)⟩
    by_cases c : a.1.party = i ∧ a.1.name = name
    · have c₀ : a₀.1 = i ∧ a₀.2.1 = l := ⟨k.1.trans c.1, e.1 c.2⟩
      simp [c, c₀, k.2.2.2.1]
    · have c₀ : ¬ (a₀.1 = i ∧ a₀.2.1 = l) := fun x => c ⟨k.1.symm.trans x.1, e.2 x.2⟩
      simpa only [List.find?_cons, c, c₀, decide_false] using ih
/-- A stored share has a twin below. -/
theorem stored_kept (h : Rel mat Γ H E g z enc enc₀ s (b, r) d t b₀) {i name k} (hk : s.stored i name = some k) :
    k.1.party = i ∧ k.1.name = name ∧ ∃ a₀, Kept z s.seeds r.1 k a₀ := by
  have hn : k.1.party = i ∧ k.1.name = name := by have := List.find?_some hk; exact of_decide_eq_true this
  have hm := List.mem_of_find?_eq_some hk
  refine ⟨hn.1, hn.2, ?_⟩
  have := h.disk
  generalize s.disk = u, t.disk = u₀ at this hm
  induction this with
  | nil => cases hm
  | cons e _ ih =>
    rcases List.mem_cons.1 hm with rfl | hm
    · exact ⟨_, e⟩
    · exact ih hm
theorem find_stored (s : State p π) (i name) : find (s.disk.map (·.1)) i name = (s.stored i name).map (·.1) := by
  rw [find, List.find?_map]; rfl
theorem ev_foldlM {γ : Type} {k : α → γ → Code p π α} {k₀ : α → γ → Records.Code p π.bare α} (l : List γ)
    (h : ∀ a, ∀ i ∈ l, ev mat Γ H E g z b (k a i) r = (evR g z b₀ (k₀ a i), r)) (a : α) :
    ev mat Γ H E g z b (l.foldlM k a) r = (evR g z b₀ (l.foldlM k₀ a), r) := by
  induction l generalizing a with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldlM_cons, List.foldlM_cons, ev_bind, evR_bind, h a i List.mem_cons_self, ih fun a j hj => h a j (List.mem_cons_of_mem _ hj)]
theorem ev_mapM {γ : Type} {k : γ → Code p π α} {k₀ : γ → Records.Code p π.bare α} (l : List γ)
    (h : ∀ i ∈ l, ev mat Γ H E g z b (k i) r = (evR g z b₀ (k₀ i), r)) :
    ev mat Γ H E g z b (l.mapM k) r = (evR g z b₀ (l.mapM k₀), r) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.mapM_cons, List.mapM_cons, ev_bind, evR_bind, h i List.mem_cons_self, ev_bind, evR_bind,
      ih fun j hj => h j (List.mem_cons_of_mem _ hj)]; rfl
theorem calm_part {o} (x : Proc p π) (sid e G n a) : Calm o (part x sid e G n a) := by
  refine Calm.foldlM (fun a i => ?_) _ _
  exact Calm.bind calm_ask fun _ => Calm.bind calm_ask fun _ => Calm.bind calm_ask fun _ => Calm.pure _
theorem calm_partR {o} (x : Records.Proc p π.bare) (sid V G n a) : Calm o (Records.part x sid V G n a) := by
  refine Calm.foldlM (fun a i => ?_) _ _
  exact Calm.bind (calm_askR _) fun _ => Calm.bind (calm_askR _) fun _ => Calm.bind (calm_askR _) fun _ => Calm.pure _
theorem nth_neg {n : ℕ} (w : Fin n → Fq) (k) : nth (-w) k = -nth w k := by unfold nth; split_ifs <;> simp
/-- The parts agree: a pad that is added by number is added or taken off by the order of parties. -/
theorem ev_part {σ ap n x y f sid e a W G} (T : Twins g z σ ap r n x y f) (ha : a.1 = y.job) (hb : r.1.batch sid = some a)
    (he : r.1.get e = some (.group a W G)) (hG : G ⊆ x.duty.who.com.members) (k u) :
    ev mat Γ H E g z b (part x sid e G k u) r = (evR g z b₀ (Records.part y a W G k u), r) := by
  have hx := T.member.1
  unfold part Records.part
  dsimp only
  rw [← T.same.2.1, ← T.same.2.2.2.2.2.1, ha, T.com, T.party.1]
  refine ev_foldlM _ (fun u i hi => ?_) _
  obtain ⟨ne, hi⟩ := mem_erase.1 (mem_toList.1 hi)
  have p₁ := T.pair ha hb hx (hG hi)
  have p₂ := T.pair ha hb (hG hi) hx
  erw [ev_bind, ev_quiet, val_half p₁, ev_bind, ev_quiet, val_half p₂, ev_bind, ev_quiet]
  refine Prod.ext ?_ rfl
  simp only [ev_pure, evR_bind, evR_ask, evR_pure]
  rcases lt_trichotomy (x.num x.party) (x.num i) with lt | e | lt
  · rw [min_eq_right lt.le, max_eq_left lt.le, val_pad p₁ he lt, min_comm, max_comm]
    rcases ne.lt_or_gt with q | q <;> simp [lt, q, q.not_gt, nth_neg, sub_eq_add_neg] <;> rfl
  · exact absurd (num_same T.member.2.1 hx (hG hi) e).symm ne
  · rw [min_eq_left lt.le, max_eq_right lt.le, val_pad p₂ he lt]
    rcases ne.lt_or_gt with q | q <;> simp [lt.not_gt, q, q.not_gt, nth_neg, sub_eq_add_neg] <;> rfl
theorem law1_masked {sid a i l u v} (hp : r.1.pair sid i l = some (a, u, v)) (o e κ k) :
    law1 mat Γ H E g z (masked o e sid i l κ k) (b, r) = .pure (k + g.1 (.mask o e.2 e.1 a u v κ), b, r) := by
  have e₁ : ev mat Γ H E g z b (ask (.mask o e.2 e.1 sid i l κ)) r = (g.1 (.mask o e.2 e.1 a u v κ), r) :=
    (ev_quiet b).trans (congrArg (·, r) (val_mask hp ..))
  have e₂ : ev mat Γ H E g z b (masked o e sid i l κ k) r = (k + g.1 (.mask o e.2 e.1 a u v κ), r) :=
    (ev_map b _ _ r).trans (congrArg (fun u : Key × Rec p π => (k + u.1, u.2)) e₁)
  exact (law1_calm (o := false) (c := masked o e sid i l κ k) (.map _ calm_ask) b r).trans (by rw [e₂])
theorem lawR_masked (o e a i l κ k) :
    lawR g z (Records.masked o e a i l κ k) b₀ = .pure (k + g.1 (.mask o e.2 e.1 a i l κ), b₀) :=
  lawR_calm (o := false) (c := Records.masked o e a i l κ k) (.map _ (calm_askR _)) b₀

/-! ## Purposes, records and slots -/
/-- The record after the first part of a program. -/
theorem ev_step (F : Fine Γ z z' enc enc₀) (good : Good z.public mat Γ H E g r) {c : Code p π β} {f : β → Code p π α} {a}
    (he : ev mat Γ H E g z b (c >>= f) r = (a, r')) (nb : ¬ r'.2.bad) : ∃ v r₁, ev mat Γ H E g z b c r = (v, r₁) ∧ ¬ r₁.2.bad ∧
      Good z.public mat Γ H E g r₁ ∧ Later r r₁ ∧ Later r₁ r' ∧ ev mat Γ H E g z b (f v) r₁ = (a, r') := by
  rw [ev_bind] at he
  have L := (ev_good (mat := mat) (Γ := Γ) (H := H) (E := E) (g := g) (z := z) b F.keeps (f (ev mat Γ H E g z b c r).1)
    (r := (ev mat Γ H E g z b c r).2)).1
  rw [he] at L
  have n₁ := fun q => nb (L.bad q)
  exact ⟨_, _, rfl, n₁, (ev_good b F.keeps c).2 good n₁, (ev_good b F.keeps c).1, L, he⟩
theorem hash_post (F : Fine Γ z z' enc enc₀) (good : Good z.public mat Γ H E g r) {x : Node p π} {a} (he : ev mat Γ H E g z b (hash x) r = (a, r'))
    (nb : ¬ r'.2.bad) : Good z.public mat Γ H E g r' ∧ Logged r' x a := by
  cases he
  exact ⟨next_good F.keeps good _ nb, hash_logged F good _ nb⟩
theorem twin_left {γ δ : Type} {R : γ → δ → Prop} {l l'} (h : List.Forall₂ R l l') {y} (hy : y ∈ l') : ∃ x ∈ l, R x y := by
  induction h with
  | nil => cases hy
  | cons k _ ih =>
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨_, List.mem_cons_self, k⟩
    · exact (ih hy).imp fun _ k => ⟨List.mem_cons_of_mem _ k.1, k.2⟩
/-- A digest with a meaning is not zero. -/
theorem get_ne (h : Good z.public mat Γ H E g r) {e m} (q : r.1.get e = some m) : e ≠ 0 := by
  obtain ⟨y, hy, -⟩ := Option.map_eq_some_iff.1 q
  obtain ⟨-, x, k, hx⟩ := h.wf.source y (List.mem_of_find?_eq_some hy)
  have e : y.1 = e := by have := List.find?_some hy; exact of_decide_eq_true this
  exact e ▸ (h.wf.lt _ _ _ hx).2.2.1
theorem blank_purpose (u : Purpose p π.bare) (R : Records.Record p π.bare) : (Core.blank u R).purpose = (u.1, R.label, R.com) := by
  obtain ⟨_ | _, _⟩ := u <;> rfl
/-- The purpose behind the digest of a record, also of one with a wrong form. -/
def behindRecord (c : Core p π) (e : Digest) : Option (Purpose p π.bare) := ((c.record e).map (·.1)).or (c.stray e)
/-- The old name in a purpose has the purpose of the old record. -/
theorem aim_old {c : Core p π} (h₀ : c.get 0 = none) {parent} (h : ∀ y ∈ c.record parent, (y.1.1, y.2.label, y.2.com) = y.1) (label origin com) :
    (c.aim label origin parent com).1.map Label.purpose = behindRecord c parent := by
  unfold Core.aim behindRecord
  split_ifs with k
  · rw [k.2, Core.record, Core.stray, h₀]; rfl
  · split
    · rename_i y a e _
      split_ifs with q
      · rw [e, q]; rfl
      · rw [e, Option.map_some, Option.map_some, blank_purpose, h y e]; rfl
    · rename_i y e _
      rw [e, Option.map_some, Option.map_some, blank_purpose, h y e]; rfl
    · rename_i e
      rw [e, Option.map_map]
      cases c.stray parent
      · rfl
      · exact congrArg some (blank_purpose ..)
/-- A hashed record has the purpose that it names, with its label and committee. -/
theorem record_of (h : Good z.public mat Γ H E g r) {u links e} (l : Logged r (.record u links) e) :
    behindRecord r.1 e = r.1.purpose u ∧ ∀ y ∈ r.1.record e, (y.1.1, y.2.label, y.2.com) = y.1 := by
  obtain ⟨k, _, q⟩ := l.get h
  have h₁ : (r.1.sized k).purpose u = r.1.purpose u := rfl
  simp only [Core.meaning, h₁, Option.bind_eq_bind] at q
  simp only [behindRecord, Core.record, Core.stray, q]
  rcases r.1.purpose u with _ | y
  · exact ⟨rfl, nofun⟩
  · rw [Option.bind_some]
    split_ifs
    · exact ⟨rfl, fun _ e => by cases e; rfl⟩
    · exact ⟨rfl, nofun⟩
theorem calm_named {o} (c : Record p π) : Calm o (named c) := (calm_hash _).bind fun _ => .map _ (calm_hash _)
theorem calm_sound {o} (u) (c : Record p π) (links) : Calm o (sound enc u c links) := .map _ (.each fun _ => .ite (calm_signedBy ..) trivial)
theorem calm_checkRecord {o} (u) (R : Records.Record p π.bare) (links) : Calm o (checkRecord enc₀ u R links) :=
  .map _ (.each fun _ => calm_signedByR ..)
theorem named_post (F : Fine Γ z z' enc enc₀) (good : Good z.public mat Γ H E g r) {c : Record p π} {u a}
    (he : ev mat Γ H E g z b (named c) r = ((u, a), r')) (nb : ¬ r'.2.bad) :
    Logged r' (.purpose c.label c.origin c.parent c.f c.T c.ids) u ∧ Logged r' (.record u c.links) a := by
  obtain ⟨v, r₁, e₁, n₁, g₁, -, L, he⟩ := ev_step F good he nb
  cases he
  exact ⟨(hash_post F good e₁ n₁).2.mono L, hash_logged F g₁ _ nb⟩
/-- The form that a record has once it has passed its check. -/
def Formed (c : Record p π) : Prop := c.com.Ok ∧ 1 ≤ c.com.f ∧ Set.InjOn c.keys c.com.members ∧ (everyone c.com).map c.keys = c.links ∧
  (everyone c.com).map c.vk = c.ids.map some
theorem sound_form {u ok r₁} {c : Record p π} {links} (he : ev mat Γ H E g z b (sound enc u c links) r = (ok, r₁)) (hok : ok) : Formed c := by
  rw [sound, ev_map] at he
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  exact ⟨hok.1, hok.2.1, hok.2.2.1, hok.2.2.2.1, hok.2.2.2.2.1⟩
theorem Formed.seated {pub} {c : Sheet π} (h : Formed (c.seated (p := p) pub)) : Seated pub (c.seated pub) := seated_of h.1 h.2.2.2.2
/-- The meaning of a record for key generation. -/
theorem names_first (good : Good z.public mat Γ H E g r) {c : Sheet π} {u a} (lu : Logged r (.purpose c.label c.origin c.parent c.f c.T c.ids) u)
    (la : Logged r (.record u c.links) a) (ho : c.origin = 0) (hp : c.parent = 0) (form : Formed (c.seated z.public)) :
    Names r.1 (c.seated z.public) u a (none, 2 * mark c.label c.ids, (c.seated z.public).com)
      ⟨2 * mark c.label c.ids, (c.seated z.public).com, (c.seated z.public).keys⟩ := by
  obtain ⟨k, q⟩ := get_purpose good lu
  rw [Core.aim, if_pos ⟨ho, hp⟩] at q
  exact ⟨q, get_record good q rfl form.1 form.2.2.2.1 la, rfl, rfl⟩
/-- The meaning of a record that takes the shares of the name `old`. -/
theorem names_next (good : Good z.public mat Γ H E g r) {c : Sheet π} {u a old} (lu : Logged r (.purpose c.label c.origin c.parent c.f c.T c.ids) u)
    (la : Logged r (.record u c.links) a) (ho : r.1.label c.origin = some old) (hp : r.1.record c.parent = some (old.purpose, old.record))
    (form : Formed (c.seated z.public)) : Names r.1 (c.seated z.public) u a (some old, 2 * mark c.label c.ids, (c.seated z.public).com)
      ⟨2 * mark c.label c.ids, (c.seated z.public).com, (c.seated z.public).keys⟩ := by
  obtain ⟨k, q⟩ := get_purpose good lu
  have h₁ : (r.1.sized k).label c.origin = _ := ho
  have h₂ : (r.1.sized k).record c.parent = _ := hp
  simp only [Core.aim, get_ne good (label_get.1 ho), false_and, if_false, h₁, h₂, if_true] at q
  exact ⟨q, get_record good q rfl form.1 form.2.2.2.1 la, rfl, rfl⟩
/-- What a passed check of a record shows, and that the check below passes too. -/
theorem sound_post (F : Fine Γ z z' enc enc₀) (good : Good z.public mat Γ H E g r) {σ ap b' u ok u₀ a R r₁} {c : Record p π} {links}
    (he : ev mat Γ H E g z b (sound enc u c links) r = (ok, r₁)) (nb : ¬ r₁.2.bad) (L : Later r₁ r') (good' : Good z.public mat Γ H E g r')
    (B : Books g z enc enc₀ σ ap r' b b' b₀) (N : Names r'.1 c u a u₀ R) (hok : ok) :
    (c.com.Ok ∧ 1 ≤ c.com.f ∧ Set.InjOn c.keys c.com.members ∧ ∀ l ∈ c.com.members, l ∉ p.C → ∃ o, (l, u, o, c.keys l) ∈ σ) ∧
      evR g z b₀ (checkRecord enc₀ u₀ R fun _ => some ()) := by
  have P := ev_each_post (mat := mat) (Γ := Γ) (H := H) (E := E) (g := g) (z := z) b F.keeps
    (f := fun l => if l ∈ c.com.members then signedBy enc c l .link (.link u (c.keys l)) (links l) else pure True) (I := fun _ => True)
    (P := fun l v r => l ∈ c.com.members → v → ∃ e σ, Logged r (.link u (c.keys l)) e ∧ holds z b c l (enc (.link, e)) σ)
    (fun _ _ _ _ => trivial) (fun _ _ _ _ k L m v => (k m v).imp fun _ => .imp fun _ q => ⟨q.1.mono L, q.2⟩)
    (fun l r good _ nb m => by
      rw [if_pos m, ev_signedBy] at nb ⊢
      exact fun ⟨σ, _, v⟩ => ⟨_, σ, hash_logged F good _ nb, v⟩) good trivial
  rw [sound, ev_map] at he
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  obtain ⟨k₁, k₂, k₃, -, -, k₄⟩ := hok
  have S (l) (hl : l ∈ c.com.members) (hi : l ∉ p.C) : (∃ o, (l, u, o, c.keys l) ∈ σ) ∧ (l, enc₀ (.link u₀ (c.keys l))) ∈ b₀.signed := by
    obtain ⟨e, τ, lg, v⟩ := P nb l hl (k₄ l hl)
    obtain ⟨u', ek, u₁, lg', m, q, m₀⟩ := B.honest F.inj hi v
    cases (lg.mono L).eq good'.wf lg'
    cases q.symm.trans N.1
    exact ⟨m, m₀⟩
  refine ⟨⟨k₁, k₂, k₃, fun l hl hi => (S l hl hi).1⟩, ?_⟩
  rw [checkRecord, evR_map, evR_each, N.2.2.1, N.2.2.2]
  exact ⟨k₁, k₂, k₃, fun l hl => (evR_signedBy (g := g) l (.link u₀ (c.keys l)) (some ())).mpr ⟨rfl, B.passes fun hi => (S l hl hi).2⟩⟩
theorem held_eq {c : Core p π} {name who k a} (hn : c.label name = some a) (hw : c.record who = some (a.purpose, a.record))
    (hk : c.get k = some (.key a.bare.key.1 a.bare.key.2)) : c.held name who k = some a := by
  rw [Core.held, hn, Option.filter_some, if_pos (decide_eq_true ⟨hw, hk⟩)]
theorem task_keygen (h : Good z.public mat Γ H E g r) {who u R e m} (hw : r.1.record who = some (u, R)) (hu : u.1 = none) (ev : Even R.label)
    (l : Logged r (.task (.keygen m) who none none) e) : r.1.task e = some (.keygen R (setting (.keygen m) R.com R.com)) := by
  obtain ⟨k, _, q⟩ := l.get h
  have h₁ : (r.1.sized k).record who = _ := hw
  rw [Core.task, q]; simp [Core.meaning, h₁, hu, ev]
theorem task_sign (h : Good z.public mat Γ H E g r) {name w B who k a e} (ha : r.1.held name who k = some a)
    (l : Logged r (.task (.sign name w B) who (some k) none) e) :
    r.1.task e = some (.sign a w B (setting (.sign name w B) a.record.com a.record.com)) := by
  obtain ⟨n, _, q⟩ := l.get h
  have h₁ : (r.1.sized n).held name who k = _ := ha
  rw [Core.task, q]; simp [Core.meaning, h₁]
theorem task_reshare (h : Good z.public mat Γ H E g r) {name who k next a u R e m} (ha : r.1.held name who k = some a) (hw : r.1.record next = some (u, R))
    (hu : u.1 = some a) (ev : Even R.label) (l : Logged r (.task (.reshare name m) who (some k) (some next)) e) :
    r.1.task e = some (.reshare a R (setting (.reshare name m) a.record.com R.com)) := by
  obtain ⟨n, _, q⟩ := l.get h
  have h₁ : (r.1.sized n).held name who k = _ := ha
  have h₂ : (r.1.sized n).record next = _ := hw
  rw [Core.task, q]; simp [Core.meaning, h₁, h₂, hu, ev]
theorem slot_spec {σ : Drawn p π} {P a} (h : σ.slot P = some a) : ∃ x, σ[a.val]? = some x ∧ P x := by
  have := List.find?_some h
  exact of_decide_eq_true this
theorem slot_congr {σ : Drawn p π} {σ₀ : Records.Drawn p π.bare} {R P P₀} (h : List.Forall₂ R σ σ₀) (e : ∀ a a₀, R a a₀ → (P₀ a₀ ↔ P a)) :
    σ₀.slot P₀ = σ.slot P := by
  refine congrArg (List.find? · _) (funext fun a => decide_eq_decide.2 ?_)
  generalize a.val = n
  induction h generalizing n with
  | nil => simp
  | cons k _ ih => cases n; exacts [by simpa using e _ _ k, by simpa using ih _]
/-- A party finds its own slot on both sides. -/
theorem Rel.slot_own (h : Rel mat Γ H E g z enc enc₀ s (b, r) d t b₀) {u u₀} (hu : r.1.purpose u = some u₀) (i ek) :
    t.seeds.slot (· = (i, u₀, ek)) = s.seeds.slot fun x => x.1 = i ∧ x.2.1 = u ∧ x.2.2.2 = ek :=
  slot_congr h.seeds fun ⟨j, v, o, k⟩ ⟨j₀, v₀, k₀⟩ ⟨e₁, e₂, e₃, _⟩ => by
    cases e₁; cases e₃
    simp only [Prod.mk.injEq]
    exact and_congr_right fun _ => Prod.mk_inj.trans <| and_congr_left fun _ => ⟨fun q => h.good.wf.inj _ _ (.purpose u₀) trivial
      (q ▸ purpose_get.1 e₂) (purpose_get.1 hu), fun q => Option.some.inj (e₂.symm.trans (q ▸ hu))⟩
end Gyre.Records.Typed
