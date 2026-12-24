import Gyre.Records.Witness.Follow
/-! # Drawing link keys, and starting a batch -/
noncomputable section
namespace Gyre.Records.Witness
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party Poly Rows Members View Event Plan Suite Ext)
open Gyre.Reshare (Committee)
open Gyre.Reshare.Witness (honest mem_honest)
variable {p : Setup} {π : Primitives} {w : Scene p π} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {B : Bat p π} {b : Book p.N π}
  {s : State p π} {T : Set (Job p π)}

theorem step_draw {i u} (hi : i ∉ p.C) (hu : ∀ x ∈ s.seeds, ¬ (x.1 = i ∧ x.2.1 = u)) (hl : s.seeds.length < π.slots) :
    Ends w b (fun r b' => r.2 = { s with seeds := s.seeds ++ [(i, u, (w.z.kem ⟨_, hl⟩).1)] } ∧ ⟨_, hl⟩ ∈ b'.shown ∧
      Signed w b' i (.link u (w.z.kem ⟨_, hl⟩).1)) (drive w.enc Γ H E (.draw i u) s) := by
  unfold drive
  simp only [dif_pos (And.intro hi (And.intro hu hl))]
  refine (ends_key _).bind fun _ _ _ ⟨e, h⟩ => ?_
  subst e
  exact (ends_sign hi _).bind fun _ _ l x => Ends.pure fun _ l' => ⟨rfl, l'.shown (l.shown h), x.2.mono l'⟩
theorem draws (u : Purpose p π) (L : List (Party p)) (nd : L.Nodup) (hL : ∀ i ∈ L, i ∉ p.C) (c : Cfg w Γ H E) (hs : Seeded w c.s.seeds c.b)
    (fresh : ∀ x ∈ c.s.seeds, x.2.1 = u → x.1 ∉ L) (room : c.s.seeds.length + L.length ≤ π.slots) :
    ∃ c' N, After L.length T c c' ∧ Seeded w c'.s.seeds c'.b ∧ c'.s.procs = c.s.procs ∧ c'.s.disk = c.s.disk ∧
      c'.s.seeds = c.s.seeds ++ N ∧ N.map (fun x => (x.1, x.2.1)) = L.map (·, u) := by
  induction L generalizing c with
  | nil => exact ⟨c, [], .refl _, hs, rfl, rfl, by simp, rfl⟩
  | cons i L ih =>
    rw [List.length_cons] at room
    have hl : c.s.seeds.length < π.slots := by omega
    obtain ⟨c₁, -, a, -, e, h1, h2⟩ := c.move (T := T) (.draw i u) nofun (P := fun _ s b' => s = { c.s with
        seeds := c.s.seeds ++ [(i, u, (w.z.kem ⟨_, hl⟩).1)] } ∧ ⟨_, hl⟩ ∈ b'.shown ∧ Signed w b' i (.link u (w.z.kem ⟨_, hl⟩).1))
      ((step_draw (hL i (by simp)) (fun x hx y => fresh x hx y.2 (by simp [y.1])) hl).imp fun r _ _ x => ⟨by
        rw [x.1]; exact ⟨List.prefix_refl _, List.prefix_append .., fun _ h => h, fun _ h => .inl h⟩, x⟩)
    obtain ⟨c₂, N, a', h3, h4, h5, h6, h7⟩ := ih (List.nodup_cons.1 nd).2 (fun j hj => hL j (by simp [hj])) c₁ (fun n x hx => by
        rw [e, List.getElem?_append] at hx
        split at hx
        · exact hs.mono a.book n x hx
        · obtain ⟨k, rfl⟩ := List.getElem?_eq_some_iff.1 hx
          obtain rfl : n = c.s.seeds.length := by simp at k; omega
          exact ⟨hl, by simp, h1, by simpa using hL i (by simp), by simpa using h2⟩)
      (fun x hx y z => by
        rw [e] at hx
        rcases List.mem_append.1 hx with hx | hx
        · exact fresh x hx y (by simp [z])
        · obtain rfl := List.mem_singleton.1 hx; exact (List.nodup_cons.1 nd).1 z) (by simp [e]; omega)
    exact ⟨c₂, (i, u, (w.z.kem ⟨_, hl⟩).1) :: N, by simpa [add_comm] using a.trans a', h3, by rw [h4, e], by rw [h5, e], by rw [h6, e]; simp, by simp [h7]⟩
theorem Seeded.unique {σ : Drawn p π} (h : Seeded w σ b) {x y} (hx : x ∈ σ) (hy : y ∈ σ) (e : x.2.2 = y.2.2) : x = y := by
  obtain ⟨a, ha⟩ := List.getElem?_of_mem hx
  obtain ⟨a', ha'⟩ := List.getElem?_of_mem hy
  obtain ⟨k, h1, -⟩ := h a x ha
  obtain ⟨k', h2, -⟩ := h a' y ha'
  obtain rfl : a = a' := congrArg Fin.val (w.apart (h1.symm.trans (e.trans h2)))
  exact Option.some.inj (ha.symm.trans ha')
/-- The honest members draw their keys for a new purpose. Each corrupt member lists a key `ck` of its own or one that was drawn before. -/
theorem makes_record (c : Cfg w Γ H E) (hs : Seeded w c.s.seeds c.b) (o : Option (Label p π)) (label : ℕ) {com : Committee p} (ok : com.Ok)
    (one : 1 ≤ com.f) (fresh : ∀ x ∈ c.s.seeds, x.2.1 ≠ (o, label, com)) (room : c.s.seeds.length + #(honest com) ≤ π.slots)
    (ck : Party p → π.kem.EK) (inj : Set.InjOn ck (p.C ∩ com.members : Finset _))
    (old : ∀ l ∈ p.C ∩ com.members, ∀ a, (w.z.kem a).1 = ck l → a.val < c.s.seeds.length)
    (enr : ∀ l ∈ p.C ∩ com.members, c.b.enrolled l = some (w.z.id l).1) :
    ∃ c' keys, After #(honest com) T c c' ∧ Seeded w c'.s.seeds c'.b ∧ c'.s.procs = c.s.procs ∧ c'.s.disk = c.s.disk ∧
      c'.s.seeds.length = c.s.seeds.length + #(honest com) ∧ (∀ x ∈ c'.s.seeds, x ∈ c.s.seeds ∨ x.2.1 = (o, label, com)) ∧
      Listed w c'.s.seeds c'.b (o, label, com) ⟨label, com, keys⟩ ∧ ∀ l ∈ p.C, keys l = ck l := by
  obtain ⟨c', N, a, h1, h2, h3, h4, h5⟩ := draws (T := T) (o, label, com) (honest com).toList (nodup_toList _)
    (fun i hi => (mem_honest.1 (mem_toList.1 hi)).2) c hs (fun x hx e => (fresh x hx e).elim) (by simpa using room)
  have : Nonempty π.kem.EK := ⟨w.spare.1⟩
  have ex : ∀ l ∈ honest com, ∃ ek, (l, (o, label, com), ek) ∈ N := fun l hl => by
    obtain ⟨⟨_, _, ek⟩, hx, e⟩ := List.mem_map.1 (h5 ▸ List.mem_map.2 ⟨l, mem_toList.2 hl, rfl⟩ : (l, (o, label, com)) ∈ _)
    cases e; exact ⟨ek, hx⟩
  choose! key hkey using ex
  have mem {l} (hl : l ∈ com.members) (hc : l ∉ p.C) : (l, (o, label, com), key l) ∈ c'.s.seeds :=
    h4 ▸ List.mem_append_right _ (hkey l (mem_honest.2 ⟨hl, hc⟩))
  have apart {l l'} (hl : l ∈ com.members) (hc : l ∉ p.C) (hl' : l' ∈ com.members) (hc' : l' ∈ p.C) : key l ≠ ck l' := fun e => by
    obtain ⟨n, hn⟩ := List.getElem?_of_mem (mem hl hc)
    obtain ⟨k, h6, -⟩ := h1 n _ hn
    rw [h4, List.getElem?_append_left (old l' (mem_inter.2 ⟨hc', hl'⟩) _ (h6.symm.trans e))] at hn
    exact fresh _ (List.mem_of_getElem? hn) rfl
  refine ⟨c', fun l => if l ∈ p.C then ck l else key l, by simpa using a, h1, h2, h3, ?_, fun x hx => ?_,
    ⟨ok, one, fun l hl l' hl' e => ?_, fun l hl => ?_, fun l hl hc => by simpa [hc] using mem hl hc, fun l hl n e => ?_⟩, fun l hl => if_pos hl⟩
  · have := congrArg List.length h5
    simp at this; simp [h4, this]
  · refine (List.mem_append.1 (h4 ▸ hx)).imp_right fun hx => ?_
    obtain ⟨_, -, e⟩ := List.mem_map.1 (h5 ▸ List.mem_map.2 ⟨x, hx, rfl⟩ : (x.1, x.2.1) ∈ _)
    exact (congrArg Prod.snd e).symm
  · by_cases d : l ∈ p.C <;> by_cases d' : l' ∈ p.C <;> simp only [d, d', if_true, if_false] at e
    · exact inj (mem_inter.2 ⟨d, hl⟩) (mem_inter.2 ⟨d', hl'⟩) e
    · exact (apart hl' d' hl d e.symm).elim
    · exact (apart hl d hl' d' e).elim
    · exact congrArg Prod.fst (h1.unique (mem hl d) (mem hl' d') e)
  · by_cases d : l ∈ p.C
    · rw [Signed, if_pos d, a.book.enrolled]; exact enr l (mem_inter.2 ⟨d, hl⟩)
    · obtain ⟨n, hn⟩ := List.getElem?_of_mem (mem hl d)
      simpa [d] using (h1 n _ hn).2.2.2.2
  · by_cases d : l ∈ p.C <;> simp only [d, if_true, if_false] at e
    · have := old l (mem_inter.2 ⟨d, hl⟩) n e
      exact a.book.shown (hs n _ (List.getElem?_eq_getElem this)).2.2.1
    · obtain ⟨n', hn⟩ := List.getElem?_of_mem (mem hl d)
      obtain ⟨k, h6, h7, -⟩ := h1 n' _ hn
      exact w.apart (h6.symm.trans e.symm) ▸ h7

/-! ## Starts, dealings and tests -/
def Scene.fresh (w : Scene p π) (job : Job p π) : Sigs p π := job.fresh.elim (fun _ => none) fun x => w.links x.1 x.2
theorem step_start (ok : B.Ok w b) (hσ : s.seeds = B.σ) (new : ∀ x ∈ B.job.fresh, Listed w B.σ b x.1 x.2) {i} (hi : i ∈ B.D)
    (hl : s.procs.length < p.procs) (hn : ∀ n ∈ B.job.name, (s.stored i n).isSome) :
    Ends w b (fun r b' => r.2 = { s with procs := s.procs ++ [B.fresh w i] } ∧ Signed w b' i (.hello s.procs.length B.job w.spare.1))
      (drive w.enc Γ H E (.start i B.job (w.fresh B.job)) s) := by
  have hm := ok.members i (ok.dealers i hi)
  unfold drive
  simp only [hσ, ok.seeded.slot_eq (ok.listed.drawn i hm (ok.honest i hi)) (ok.slot i hi)]
  refine Gives.bind (a := True) ?_ ?_
  · unfold Scene.fresh
    cases e : B.job.fresh with
    | none => exact Gives.pure rfl
    | some x => exact (new x e).checks
  rw [if_pos ⟨hl, trivial, ok.listed.ok, hm, hn⟩]
  exact (Gives.closed w.drawn).bind ((ends_sign (ok.honest i hi) _).bind fun _ _ _ x => Ends.pure fun _ l => ⟨by rw [← hσ]; rfl, x.2.mono l⟩)
theorem starts (L : List (Party p)) (hL : ∀ i ∈ L, i ∈ B.D) (c : Cfg w Γ H E) (ok : B.Ok w c.b) (hσ : c.s.seeds = B.σ)
    (new : ∀ x ∈ B.job.fresh, Listed w B.σ c.b x.1 x.2) (hl : c.s.procs.length + L.length ≤ p.procs)
    (hn : ∀ n ∈ B.job.name, ∀ i ∈ L, (c.s.stored i n).isSome) :
    ∃ c', After L.length T c c' ∧ c'.s = { c.s with procs := c.s.procs ++ L.map (B.fresh w) } ∧
      ∀ k i, L[k]? = some i → Signed w c'.b i (.hello (c.s.procs.length + k) B.job w.spare.1) := by
  induction L generalizing c with
  | nil => exact ⟨c, .refl _, by simp, by simp⟩
  | cons i L ih =>
    rw [List.length_cons] at hl
    obtain ⟨c₁, -, a, -, e, h1⟩ := c.move (T := T) (.start i B.job (w.fresh B.job)) nofun (P := fun _ s b' =>
        s = { c.s with procs := c.s.procs ++ [B.fresh w i] } ∧ Signed w b' i (.hello c.s.procs.length B.job w.spare.1))
      ((step_start ok hσ new (hL i (by simp)) (by omega) fun n x => hn n x i (by simp)).imp fun r _ _ x => ⟨by
        rw [x.1]; exact ⟨List.prefix_refl _, List.prefix_refl _, fun _ h => h, fun _ h => .inl h⟩, x⟩)
    obtain ⟨c₂, a', e', h2⟩ := ih (fun j hj => hL j (by simp [hj])) c₁ (ok.mono a.book) (by rw [e]; exact hσ)
      (fun x hx => (new x hx).mono (List.prefix_refl _) a.book) (by simp [e]; omega) fun n x j hj => by rw [e]; exact hn n x j (by simp [hj])
    refine ⟨c₂, by simpa [add_comm] using a.trans a', by rw [e', e]; simp, fun k j hk => ?_⟩
    cases k with
    | zero => cases hk; exact h1.mono a'.book
    | succ k => simpa [e, add_assoc, add_comm 1] using h2 k j hk
/-- The list that names a new process for each honest member of the committee, and lists the corrupt members `X`. -/
def listing (c : Committee p) (base : ℕ) (X : Finset (Party p)) : Members p := fun j =>
  if j ∈ honest c then some (base + (honest c).toList.idxOf j) else if j ∈ X then some 0 else none
/-- The batch in which all honest members deal. -/
abbrev whole (job : Job p π) (s : State p π) (X : Finset (Party p)) (slot : Party p → Slot π) (key : Vec 5 Fq[X]) : Bat p π :=
  ⟨job, listing job.com s.procs.length X, honest job.com, s.seeds, slot, key⟩
/-- The honest members make a quorum, and one list holds them with the corrupt members `X`. -/
structure Quorum (c : Committee p) (X : Finset (Party p)) : Prop where
  sub : X ⊆ p.C ∩ c.members
  quorum : c.T ≤ #(honest c)
  cap : #(honest c) + #X ≤ c.T + c.f
theorem listing_some {c : Committee p} {n X i} : (listing c n X i).isSome ↔ i ∈ honest c ∪ X := by
  unfold listing; split_ifs <;> simp_all
/-- All honest members of the job's committee start, deal and test. -/
theorem begin (c : Cfg w Γ H E) (job : Job p π) {X} (q : Quorum job.com X) (key : Vec 5 Fq[X]) (hs : Seeded w c.s.seeds c.b)
    (own : Listed w c.s.seeds c.b job.purpose job.record) (new : ∀ x ∈ job.fresh, Listed w c.s.seeds c.b x.1 x.2)
    (hl : c.s.procs.length + #(honest job.com) ≤ p.procs) (hn : ∀ n ∈ job.name, ∀ i ∈ honest job.com, (c.s.stored i n).isSome) :
    ∃ slot c', let B := whole job c.s X slot key
      After (3 * #B.D) {job} c c' ∧ B.Ok w c'.b ∧ c'.s.seeds = c.s.seeds ∧ c'.s.disk = c.s.disk ∧
      c'.s.procs.length = c.s.procs.length + #B.D ∧ B.At (B.proc w [] fun _ => []) c'.s := by
  have ex : ∀ j ∈ honest job.com, ∃ a, (w.z.kem a).1 = job.record.keys j := fun j hj => by
    obtain ⟨n, h⟩ := List.getElem?_of_mem (own.drawn j (mem_honest.1 hj).1 (mem_honest.1 hj).2)
    exact let ⟨_, e, _⟩ := hs n _ h; ⟨_, e.symm⟩
  obtain ⟨j₀, hj₀⟩ : (honest job.com).Nonempty := card_pos.1 (by have := q.quorum; have := own.ok.2.1; unfold Job.com at *; omega)
  have : Nonempty (Slot π) := ⟨(ex j₀ hj₀).choose⟩
  choose! slot hslot using ex
  refine ⟨slot, ?_⟩
  set B := whole job c.s X slot key
  have ok : B.Ok w c.b := ⟨hs, own, hslot, fun j hj => (mem_honest.1 hj).2, fun j hj => listing_some.2 (mem_union_left _ hj),
    fun j hj => (mem_union.1 (listing_some.1 hj)).elim (fun x => (mem_honest.1 x).1) fun x => (mem_inter.1 (q.sub x)).2, q.quorum,
    (card_le_card fun j hj => listing_some.1 (mem_filter.1 hj).2).trans ((card_union_le _ _).trans q.cap)⟩
  have num {j} (hj : j ∈ B.D) : B.M j = some (B.num j) ∧ B.num j = c.s.procs.length + B.D.toList.idxOf j := by
    simp only [Bat.num, B, listing, if_pos hj, Option.getD_some, and_self]
  obtain ⟨c₁, a₁, e₁, hello⟩ := starts (B := B) (T := {job}) B.D.toList (fun i hi => mem_toList.1 hi) c ok rfl new (by simpa using hl)
    fun n x i hi => hn n x i (mem_toList.1 hi)
  have hello' : ∀ i m, B.M i = some m → Signed w c₁.b i (.hello m B.job w.spare.1) := fun i m e => by
    by_cases d : i ∈ B.D
    · obtain rfl : _ = m := Option.some.inj ((num d).1.symm.trans e)
      rw [(num d).2]; exact hello _ i (List.getElem?_idxOf (mem_toList.2 d))
    · have hm := ok.members i (by simp [e])
      have hc : i ∈ p.C := by by_contra x; exact d (mem_honest.2 ⟨hm, x⟩)
      have := (own.signed i hm).mono a₁.book
      unfold Signed at this ⊢
      rwa [if_pos hc] at this ⊢
  obtain ⟨c₂, h₂, d₂, heads⟩ := group (B := B) (a := B.fresh w) (a' := B.dealt w) (fun _ => rfl)
    (fun j => .deal (B.num j) B.M (fun _ => w.spare.1) (B.hellos w) fun _ => none) nofun (fun _ => [])
    (fun j _ _ b => Signed w b j (.head B.sid (B.head w j))) (fun _ _ _ _ _ x y => y.mono x.book) (c₀ := c₁) (fun j hj => by
      rw [e₁, (num hj).2]; simp [List.getElem?_append_right, List.getElem?_idxOf (mem_toList.2 hj)])
    fun j hj _ c' x sd e => by
      unfold drive
      simp only [Move.proc, e, sd, e₁]
      exact Ends.map ((deals (ok.mono (a₁.trans x).book) hj (num hj).1 fun i m y => (hello' i m y).mono x.book).imp fun r _ _ y =>
        ⟨by rw [y.1]; exact ⟨rfl, by simp, by simp [sd, e₁, B], fun _ h => h, fun _ h => .inl h⟩, y.2⟩)
  obtain ⟨c₃, h₃, d₃⟩ := group' (B := B) (a' := B.proc w [] fun _ => []) (fun _ => rfl)
    (fun j => .test (B.num j) B.D (B.heads w) (fun i => some (w.on i (.head B.sid (B.head w i)))) fun _ => none) nofun h₂.here
    fun j hj _ c' x e => by
      rw [drive_at (B := B) e rfl rfl trivial]; unfold step
      generalize place Γ H E c'.s (B.dealt w j) = pl
      obtain ⟨_, _⟩ := pl
      dsimp only
      rw [if_neg (by simp [Bat.dealt, Bat.fresh])]
      exact Ends.map ((passes (ok.mono ((a₁.trans h₂.after).trans x).book) hj fun i hi => (heads i hi).choose_spec.2.mono x.book).imp
        fun r _ _ y => by rw [y]; exact moved_set ..)
  have all := (a₁.trans h₂.after).trans h₃.after
  exact ⟨c₃, all.mono (by simp; omega), ok.mono all.book, by rw [h₃.seeds, h₂.seeds, e₁],
    by rw [d₃, d₂, Keyed.Witness.flat_nil, List.append_nil, e₁], by rw [h₃.count, h₂.count, e₁]; simp, h₃.here⟩
end Gyre.Records.Witness
