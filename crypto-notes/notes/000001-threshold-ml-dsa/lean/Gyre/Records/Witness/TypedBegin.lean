import Gyre.Records.Witness.TypedFollow
/-! # Drawing link keys, and starting a batch -/
noncomputable section
namespace Gyre.Records.Typed.Witness
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party Poly Rows Members View Event Plan Suite Ext)
open Gyre.Reshare (Committee)
open Gyre.Reshare.Witness (honest mem_honest)
open Gyre.Keyed (Digest)
set_option linter.unusedSectionVars false
variable {p : Setup} {π : Primitives} [Inhabited π.kem.EK] {w : Scene p π} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {B : Bat p π}
  {b : Book p.N π} {s : State p π} {T : Set Mark} {label : Bytes} {origin : Digest} {old : Option (Digest × List π.kem.EK)} {com : Committee p}

/-- The identity keys of the members, in the order of their points. -/
def idsOf (pub : Public p.N π) (c : Committee p) : List π.sig.PK := (everyone c).map pub
/-- The identity keys of the members name the committee, and each member stands at its number. -/
structure Seated (pub : Public p.N π) (c : Committee p) : Prop where
  names : seats pub c.f c.T (idsOf pub c) = c
  place : ∀ j ∈ c.members, (everyone c)[num c j - 1]? = some j
/-- The digest of the old record, or 0. -/
def Scene.parent (w : Scene p π) (old : Option (Digest × List π.kem.EK)) : Digest := old.elim 0 fun x => w.hash (.record x.1 x.2)
/-- The purpose of a record of the committee. -/
def Scene.aim (w : Scene p π) (label : Bytes) (origin : Digest) (old : Option (Digest × List π.kem.EK)) (c : Committee p) : Digest :=
  w.hash (.purpose label origin (w.parent old) c.f c.T (idsOf w.z.public c))
/-- The record of the committee with the link keys `key`. -/
def Scene.sheet (w : Scene p π) (label : Bytes) (origin parent : Digest) (c : Committee p) (key : Party p → π.kem.EK) : Record p π :=
  ⟨⟨label, origin, parent, c.f, c.T, idsOf w.z.public c, (everyone c).map key⟩, c, fun j => if j ∈ c.members then key j else default,
    fun j => (idsOf w.z.public c)[num c j - 1]?⟩
theorem Seated.vk (st : Seated w.z.public com) {parent key j} (hj : j ∈ com.members) :
    (w.sheet label origin parent com key).vk j = some (w.z.public j) := by
  simp only [Scene.sheet, idsOf, List.getElem?_map, st.place j hj, Option.map_some]
theorem Seated.sheet (st : Seated w.z.public com) {parent key} :
    (w.sheet label origin parent com key).toSheet.seated w.z.public = w.sheet label origin parent com key := by
  simp only [Scene.sheet, Sheet.seated, st.names]
  congr 1
  funext j
  split; swap; · rfl
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, st.place j ‹_›]; rfl
theorem step_draw (st : Seated w.z.public com) {i u} (e : w.aim label origin old com = u) (hi : i ∈ honest com)
    (hu : ∀ x ∈ s.seeds, ¬ (x.1 = i ∧ x.2.1 = u)) (hl : s.seeds.length < π.slots) :
    Ends w b (fun r b' => r.2 = { s with seeds := s.seeds ++ [(i, u, old.map (·.1), (w.z.kem ⟨_, hl⟩).1)] } ∧ ⟨_, hl⟩ ∈ b'.shown ∧
      Signed w b' i .link (.link u (w.z.kem ⟨_, hl⟩).1)) 
      (drive w.enc w.mat Γ H E w.z.public (.draw i label origin old com.f com.T (idsOf w.z.public com)) s) := by
  unfold drive
  refine Gives.bind (a := u) (Gives.bind (a := w.parent old) ?_ (e ▸ gives_hash _)) ?_
  · cases old
    exacts [Gives.pure rfl, gives_hash _]
  rw [dif_pos ⟨st.names.symm ▸ (mem_honest.1 hi).symm, hu, hl⟩]
  refine (ends_key _).bind fun _ _ _ ⟨e, h⟩ => ?_
  subst e
  exact (ends_sign (mem_honest.1 hi).2 _ _).bind fun _ _ l x => Ends.pure fun _ l' => ⟨rfl, l'.shown (l.shown h), x.2.mono l'⟩
theorem draws (st : Seated w.z.public com) {u} (hu : w.aim label origin old com = u) (L : List (Party p)) (nd : L.Nodup) (hL : ∀ i ∈ L, i ∈ honest com)
    (c : Cfg w Γ H E) (hs : Seeded w c.s.seeds c.b) (fresh : ∀ x ∈ c.s.seeds, x.2.1 = u → x.1 ∉ L) (room : c.s.seeds.length + L.length ≤ π.slots) :
    ∃ c' N, After L.length T c c' ∧ Seeded w c'.s.seeds c'.b ∧ c'.s.procs = c.s.procs ∧ c'.s.disk = c.s.disk ∧
      c'.s.seeds = c.s.seeds ++ N ∧ N.map (fun x => (x.1, x.2.1, x.2.2.1)) = L.map (·, u, old.map (·.1)) := by
  induction L generalizing c with
  | nil => exact ⟨c, [], .refl _, hs, rfl, rfl, by simp, rfl⟩
  | cons i L ih =>
    rw [List.length_cons] at room
    have hl : c.s.seeds.length < π.slots := by omega
    obtain ⟨c₁, -, a, -, e, h1, h2⟩ := c.move (T := T) (.draw i label origin old com.f com.T (idsOf w.z.public com)) (P := fun _ s b' => s = { c.s with
        seeds := c.s.seeds ++ [(i, u, old.map (·.1), (w.z.kem ⟨_, hl⟩).1)] } ∧ ⟨_, hl⟩ ∈ b'.shown ∧
        Signed w b' i .link (.link u (w.z.kem ⟨_, hl⟩).1))
      ((step_draw st hu (hL i (by simp)) (fun x hx y => fresh x hx y.2 (by simp [y.1])) hl).imp fun r _ _ x => ⟨by
        rw [x.1]; exact .same (List.prefix_refl _) (List.prefix_append ..), x⟩)
    obtain ⟨c₂, N, a', h3, h4, h5, h6, h7⟩ := ih (List.nodup_cons.1 nd).2 (fun j hj => hL j (by simp [hj])) c₁ (fun n x hx => by
        rw [e, List.getElem?_append] at hx
        split at hx
        · exact hs.mono a.book n x hx
        · obtain ⟨k, rfl⟩ := List.getElem?_eq_some_iff.1 hx
          obtain rfl : n = c.s.seeds.length := by simp at k; omega
          exact ⟨hl, by simp, h1, by simpa using (mem_honest.1 (hL i (by simp))).2, by simpa using h2⟩)
      (fun x hx y z => by
        rw [e] at hx
        rcases List.mem_append.1 hx with hx | hx
        · exact fresh x hx y (by simp [z])
        · obtain rfl := List.mem_singleton.1 hx; exact (List.nodup_cons.1 nd).1 z) (by simp [e]; omega)
    exact ⟨c₂, (i, u, old.map (·.1), (w.z.kem ⟨_, hl⟩).1) :: N, by simpa [add_comm] using a.trans a', h3, by rw [h4, e], by rw [h5, e],
      by rw [h6, e]; simp, by simp [h7]⟩
theorem Seeded.unique {σ : Drawn p π} (h : Seeded w σ b) {x y} (hx : x ∈ σ) (hy : y ∈ σ) (e : x.2.2.2 = y.2.2.2) : x = y := by
  obtain ⟨a, ha⟩ := List.getElem?_of_mem hx
  obtain ⟨a', ha'⟩ := List.getElem?_of_mem hy
  obtain ⟨k, h1, -⟩ := h a x ha
  obtain ⟨k', h2, -⟩ := h a' y ha'
  obtain rfl : a = a' := congrArg Fin.val (w.apart (h1.symm.trans (e.trans h2)))
  exact Option.some.inj (ha.symm.trans ha')
/-- The honest members draw their keys for a new purpose. Each corrupt member lists a key `ck` of its own or one that was drawn before. -/
theorem makes_record (c : Cfg w Γ H E) (hs : Seeded w c.s.seeds c.b) (label origin old) {com : Committee p} (ok : com.Ok) (one : 1 ≤ com.f)
    (st : Seated w.z.public com) (fresh : ∀ x ∈ c.s.seeds, x.2.1 ≠ w.aim label origin old com) (room : c.s.seeds.length + #(honest com) ≤ π.slots)
    (ck : Party p → π.kem.EK) (inj : Set.InjOn ck (p.C ∩ com.members : Finset _))
    (early : ∀ l ∈ p.C ∩ com.members, ∀ a, (w.z.kem a).1 = ck l → a.val < c.s.seeds.length) :
    ∃ c' keys, let R := w.sheet label origin (w.parent old) com keys
      After #(honest com) T c c' ∧ Seeded w c'.s.seeds c'.b ∧ c'.s.procs = c.s.procs ∧ c'.s.disk = c.s.disk ∧
      c'.s.seeds.length = c.s.seeds.length + #(honest com) ∧ (∀ x ∈ c'.s.seeds, x ∈ c.s.seeds ∨ x.2.1 = w.purpose R ∧ x.2.2.1 = old.map (·.1)) ∧
      Listed w c'.s.seeds c'.b (old.map (·.1)) R ∧ ∀ l ∈ p.C ∩ com.members, R.keys l = ck l := by
  set u := w.aim label origin old com with hu
  obtain ⟨c', N, a, h1, h2, h3, h4, h5⟩ := draws (T := T) st hu.symm (honest com).toList (nodup_toList _)
    (fun i hi => mem_toList.1 hi) c hs (fun x hx e => (fresh x hx e).elim) (by simpa using room)
  have ex : ∀ l ∈ honest com, ∃ ek, (l, u, old.map (·.1), ek) ∈ N := fun l hl => by
    obtain ⟨⟨_, _, _, ek⟩, hx, e⟩ := List.mem_map.1 (h5 ▸ List.mem_map.2 ⟨l, mem_toList.2 hl, rfl⟩ : (l, u, old.map (·.1)) ∈ _)
    simp only [Prod.mk.injEq] at e
    exact ⟨ek, e.1 ▸ e.2.1 ▸ e.2.2 ▸ hx⟩
  choose! key hkey using ex
  have mem {l} (hl : l ∈ com.members) (hc : l ∉ p.C) : (l, u, old.map (·.1), key l) ∈ c'.s.seeds :=
    h4 ▸ List.mem_append_right _ (hkey l (mem_honest.2 ⟨hl, hc⟩))
  have apart {l l'} (hl : l ∈ com.members) (hc : l ∉ p.C) (hl' : l' ∈ com.members) (hc' : l' ∈ p.C) : key l ≠ ck l' := fun e => by
    obtain ⟨n, hn⟩ := List.getElem?_of_mem (mem hl hc)
    obtain ⟨k, h6, -⟩ := h1 n _ hn
    rw [h4, List.getElem?_append_left (early l' (mem_inter.2 ⟨hc', hl'⟩) _ (h6.symm.trans e))] at hn
    exact fresh _ (List.mem_of_getElem? hn) rfl
  have at' {l} (hl : l ∈ com.members) : (w.sheet label origin (w.parent old) com fun l => if l ∈ p.C then ck l else key l).keys l =
      if l ∈ p.C then ck l else key l := if_pos hl
  refine ⟨c', fun l => if l ∈ p.C then ck l else key l, by simpa using a, h1, h2, h3, ?_, fun x hx => ?_,
    ⟨ok, one, fun l hl l' hl' e => ?_, st.sheet, List.map_congr_left fun l hl => at' (mem_everyone.1 hl),
      (List.map_congr_left fun l hl => st.vk (mem_everyone.1 hl)).trans (List.map_map ..).symm, fun l hl => st.vk hl, fun l hl => ?_,
      fun l hl hc => by rw [at' hl, if_neg hc]; exact mem hl hc, fun l hl n e => ?_⟩,
    fun l hl => (at' (mem_inter.1 hl).2).trans (if_pos (mem_inter.1 hl).1)⟩
  · have := congrArg List.length h5
    simp at this; simp [h4, this]
  · refine (List.mem_append.1 (h4 ▸ hx)).imp_right fun hx => ?_
    obtain ⟨_, -, e⟩ := List.mem_map.1 (h5 ▸ List.mem_map.2 ⟨x, hx, rfl⟩ : (x.1, x.2.1, x.2.2.1) ∈ _)
    exact ⟨(congrArg (·.2.1) e).symm, (congrArg (·.2.2) e).symm⟩
  · rw [at' hl, at' hl'] at e
    by_cases d : l ∈ p.C <;> by_cases d' : l' ∈ p.C <;> simp only [d, d', if_true, if_false] at e
    · exact inj (mem_inter.2 ⟨d, hl⟩) (mem_inter.2 ⟨d', hl'⟩) e
    · exact (apart hl' d' hl d e.symm).elim
    · exact (apart hl d hl' d' e).elim
    · exact congrArg Prod.fst (h1.unique (mem hl d) (mem hl' d') e)
  · by_cases d : l ∈ p.C
    · exact .inl d
    · obtain ⟨n, hn⟩ := List.getElem?_of_mem (mem hl d)
      rw [at' hl, if_neg d]; exact (h1 n _ hn).2.2.2.2
  · rw [at' hl] at e
    by_cases d : l ∈ p.C <;> simp only [d, if_true, if_false] at e
    · have := early l (mem_inter.2 ⟨d, hl⟩) n e
      exact a.book.shown (hs n _ (List.getElem?_eq_getElem this)).2.2.1
    · obtain ⟨n', hn⟩ := List.getElem?_of_mem (mem hl d)
      obtain ⟨k, h6, h7, -⟩ := h1 n' _ hn
      exact w.apart (h6.symm.trans e.symm) ▸ h7

/-! ## Starts, dealings and tests -/
/-- The share that a process reads from the disk at its start. -/
def loaded (disk : List (Held p π × Vec 5 Fq)) (i : Party p) : Job → Vec 5 Fq
  | .keygen _ => 0 | .sign name .. | .reshare name _ => ((disk.find? fun x => x.1.party = i ∧ x.1.name = name).map (·.2)).getD 0
variable (w) in
/-- The public checks of the party pass with the task and the slot, and it reads its share of `K`. -/
def Enlists (σ : Drawn p π) (disk : List (Held p π × Vec 5 Fq)) (b : Book p.N π) (d : Duty p π) (K : Vec 5 Fq[X]) (i : Party p)
    (a : Slot π) : Prop := Gives w b (enlist w.enc σ (disk.map (·.1)) i d.job d.next (w.links d.next)) (some (d, a)) ∧
  (loaded disk i d.job = fun k => (K k).eval (d.who.com.point i)) ∧ d.next.toSheet.seated w.z.public = d.next
theorem step_start {i} (hi : i ∉ p.C) (en : Enlists w s.seeds s.disk b B.duty B.key i (B.slot i)) (hl : s.procs.length < p.procs)
    (hn : B.num i = s.procs.length) :
    Ends w b (fun r b' => r.2 = { s with procs := s.procs ++ [B.fresh w i] } ∧ r.1.hello = some (B.nonce w i, w.spare.1) ∧
      Signed w b' i .hello (.hello B.duty.task (B.no i) (B.nonce w i) w.spare.1))
      (drive w.enc w.mat Γ H E w.z.public (.start i B.duty.job B.duty.next.toSheet (w.links B.duty.next)) s) := by
  unfold drive
  dsimp only
  rw [en.2.2]
  refine en.1.bind ?_
  dsimp only
  rw [if_neg (not_not.2 hl), ← hn]
  refine (Gives.closed w.drawn).bind ((gives_ask (.nonce ..)).bind ((ends_sign hi _ _).bind fun _ _ _ x => Ends.pure fun _ l =>
    ⟨?_, rfl, x.2.mono l⟩))
  rw [Bat.fresh, ← en.2.1]
  cases B.duty.job <;> rfl
theorem starts (L : List (Party p)) (hL : ∀ i ∈ L, i ∉ p.C) (c : Cfg w Γ H E)
    (en : ∀ i ∈ L, Enlists w c.s.seeds c.s.disk c.b B.duty B.key i (B.slot i)) (hl : c.s.procs.length + L.length ≤ p.procs)
    (hn : ∀ k i, L[k]? = some i → B.num i = c.s.procs.length + k) :
    ∃ c', After L.length T c c' ∧ c'.s = { c.s with procs := c.s.procs ++ L.map (B.fresh w) } ∧
      ∀ i ∈ L, Signed w c'.b i .hello (.hello B.duty.task (B.no i) (B.nonce w i) w.spare.1) := by
  induction L generalizing c with
  | nil => exact ⟨c, .refl _, by simp, by simp⟩
  | cons i L ih =>
    rw [List.length_cons] at hl
    obtain ⟨c₁, -, a, -, e, h1⟩ := c.move (T := T) (.start ..) (P := fun _ s b' =>
        s = { c.s with procs := c.s.procs ++ [B.fresh w i] } ∧ Signed w b' i .hello (.hello B.duty.task (B.no i) (B.nonce w i) w.spare.1))
      ((step_start (hL i (by simp)) (en i (by simp)) (by omega) (hn 0 i rfl)).imp fun r _ _ x => ⟨by
        rw [x.1]; exact .same (List.prefix_refl _) (List.prefix_refl _), x.1, x.2.2⟩)
    obtain ⟨c₂, a', e', h2⟩ := ih (fun j hj => hL j (by simp [hj])) c₁
      (fun j hj => by rw [e]; exact (en j (by simp [hj])).imp_left (·.mono a.book)) (by simp [e]; omega)
      fun k j hk => by rw [hn (k + 1) j hk, e]; simp; omega
    exact ⟨c₂, by simpa [add_comm] using a.trans a', by rw [e', e]; simp, fun j hj =>
      (List.mem_cons.1 hj).elim (fun x => x ▸ h1.mono a'.book) (h2 j)⟩
/-- The list that holds the hello of a new process for each honest member of the committee, and the corrupt members `X`. -/
def Scene.listing (w : Scene p π) (d : Duty p π) (base : ℕ) (X : Finset (Party p)) : Hellos p π := fun j =>
  if j ∈ honest d.who.com then some (w.g (.nonce (base + (honest d.who.com).toList.idxOf j) j d.task w.spare.1), w.spare.1)
  else if j ∈ X then some (0, w.spare.1) else none
/-- The batch in which all honest members deal. -/
abbrev Scene.whole (w : Scene p π) (d : Duty p π) (s : State p π) (X : Finset (Party p)) (o : Option Digest) (slot : Party p → Slot π)
    (key : Vec 5 Fq[X]) : Bat p π :=
  ⟨d, w.listing d s.procs.length X, honest d.who.com, fun j => s.procs.length + (honest d.who.com).toList.idxOf j, s.seeds, o, slot, key⟩
/-- The honest members make a quorum, and one list holds them with the corrupt members `X`. -/
structure Quorum (c : Committee p) (X : Finset (Party p)) : Prop where
  sub : X ⊆ p.C ∩ c.members
  quorum : c.T ≤ #(honest c)
  cap : #(honest c) + #X ≤ c.T + c.f
theorem listing_some {d : Duty p π} {n X i} : (w.listing d n X i).isSome ↔ i ∈ honest d.who.com ∪ X := by
  unfold Scene.listing; split_ifs <;> simp_all
/-- All honest members of the task's committee start, deal and test. -/
theorem begin (c : Cfg w Γ H E) (d : Duty p π) {X o} (q : Quorum d.who.com X) (key : Vec 5 Fq[X]) (hs : Seeded w c.s.seeds c.b)
    (own : Listed w c.s.seeds c.b o d.who) (hu : d.purpose = w.purpose d.who) (low : ∀ i, (key i).natDegree ≤ d.who.com.f)
    (hl : c.s.procs.length + #(honest d.who.com) ≤ p.procs)
    (en : ∀ i ∈ honest d.who.com, ∀ a, (w.z.kem a).1 = d.who.keys i → Enlists w c.s.seeds c.s.disk c.b d key i a) :
    ∃ slot c', let B := w.whole d c.s X o slot key
      After (3 * #B.D) (B.marks w) c c' ∧ B.Ok w c'.b ∧ c'.s.seeds = c.s.seeds ∧ c'.s.disk = c.s.disk ∧
      c'.s.procs.length = c.s.procs.length + #B.D ∧ B.At (B.proc w [] fun _ => []) c'.s := by
  have ex : ∀ j ∈ honest d.who.com, ∃ a, (w.z.kem a).1 = d.who.keys j := fun j hj => by
    obtain ⟨n, h⟩ := List.getElem?_of_mem (own.drawn j (mem_honest.1 hj).1 (mem_honest.1 hj).2)
    exact let ⟨_, e, _⟩ := hs n _ h; ⟨_, e.symm⟩
  obtain ⟨j₀, hj₀⟩ : (honest d.who.com).Nonempty := card_pos.1 (by have := q.quorum; have := own.ok.2.1; omega)
  have : Nonempty (Slot π) := ⟨(ex j₀ hj₀).choose⟩
  choose! slot hslot using ex
  refine ⟨slot, ?_⟩
  set B := w.whole d c.s X o slot key
  have ok : B.Ok w c.b := ⟨hs, own, hu, hslot, fun j hj => (mem_honest.1 hj).2, fun j hj => if_pos hj,
    fun j hj => (mem_union.1 (listing_some.1 hj)).elim (fun x => (mem_honest.1 x).1) fun x => (mem_inter.1 (q.sub x)).2, q.quorum,
    (card_le_card fun j hj => listing_some.1 (mem_filter.1 hj).2).trans ((card_union_le _ _).trans q.cap), low⟩
  obtain ⟨c₁, a₁, e₁, hello⟩ := starts (B := B) (T := B.marks w) B.D.toList (fun i hi => ok.honest i (mem_toList.1 hi)) c
    (fun i hi => en i (mem_toList.1 hi) _ (hslot i (mem_toList.1 hi))) (by simpa using hl) fun k i hk => by
      obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 hk
      exact congrArg _ ((nodup_toList _).idxOf_getElem ..)
  have hello' : ∀ i m, B.M i = some m → Signed w c₁.b i .hello (.hello B.duty.task (B.no i) m.1 m.2) := fun i m e => by
    by_cases k : i ∈ B.D
    · obtain rfl : _ = m := Option.some.inj ((ok.dealers i k).symm.trans e)
      exact hello i (mem_toList.2 k)
    · have hm := ok.members i (by simp [e])
      exact .inl (by_contra fun x => k (mem_honest.2 ⟨hm, x⟩))
  obtain ⟨c₂, h₂, d₂, heads⟩ := group (B := B) (a := B.fresh w) (a' := B.dealt w) (fun _ => rfl)
    (fun j => .deal (B.num j) B.M (B.hellos w) fun _ _ => none) (fun _ => [])
    (fun j _ _ b => Signed w b j .header (B.signs w j)) (fun _ _ _ _ _ x y => y.mono x.book) (c₀ := c₁) (fun j hj => by
      rw [e₁]; simp [B, List.getElem?_append_right, List.getElem?_idxOf (mem_toList.2 hj)])
    fun j hj _ c' x sd e => by
      unfold drive
      simp only [Move.proc, e, sd, e₁]
      exact Ends.map ((deals (ok.mono (a₁.trans x).book) hj fun i m y => (hello' i m y).mono x.book).imp fun r _ _ y =>
        ⟨by rw [y.1]; exact ⟨rfl, by simp, by simp [sd, e₁, B], fun _ h => h, fun _ h => .inl h, fun _ => rfl, fun _ h => h⟩, y.2.2⟩)
  obtain ⟨c₃, h₃, d₃⟩ := group' (B := B) (a' := B.proc w [] fun _ => []) (fun _ => rfl)
    (fun j => .test (B.num j) B.D (B.heads w) (B.inbox w j) (fun i => some (w.on i .header (B.signs w i))) fun _ => none)
    h₂.here fun j hj _ c' x e => by
      rw [drive_at e rfl rfl trivial]; unfold step
      generalize place Γ H E (B.dealt w j) = pl
      obtain ⟨_, _⟩ := pl
      dsimp only
      rw [if_neg (by simp [Bat.dealt, Bat.fresh])]
      exact Ends.map ((passes (ok.mono ((a₁.trans h₂.after).trans x).book) hj fun i hi => (heads i hi).choose_spec.2.mono x.book).imp
        fun r _ _ y => by rw [y]; exact moved_set ..)
  have all := (a₁.trans h₂.after).trans h₃.after
  exact ⟨c₃, all.mono (by simp; omega), ok.mono all.book, by rw [h₃.seeds, h₂.seeds, e₁],
    by rw [d₃, d₂, Keyed.Witness.flat_nil, List.append_nil, e₁], by rw [h₃.count, h₂.count, e₁]; simp, h₃.here⟩
end Gyre.Records.Typed.Witness
