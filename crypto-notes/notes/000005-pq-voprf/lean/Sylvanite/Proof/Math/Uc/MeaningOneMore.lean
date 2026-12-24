import Sylvanite.Proof.Math.Uc.Guess
/-! In the ideal world, whatever the simulator, the environment knows more values of an uncorrupt key's function
than the counted answers allow only by guessing them. -/
open ENNReal
namespace Sylvanite.Final.Uc
open Model
open Sylvanite.Comp hiding pure
variable {Q O E : Type} {R : Q → Type} {RE : E → Type} {Leak α β σ : Type}

variable (H : ∀ q, R₂ R O q) in
/-- On every path under `H` from the list `u` of points read, `P` holds of the result and the longer
list. -/
def Asks : Comp (E ⊕ Q ⊕ Point) (SumR RE (R₂ R O)) α → List Point → (α → List Point → Prop) → Prop
  | .pure a, u, P => P a u
  | .query (.inl _) k, u, P => ∀ r, Asks (k r) u P
  | .query (.inr q) k, u, P => Asks (k (H q)) (pts q ++ u) P
  | .sample _ k, u, P => ∀ b, Asks (k b) u P

variable {H : ∀ q, R₂ R O q}

namespace Asks
variable {c : Comp (E ⊕ Q ⊕ Point) (SumR RE (R₂ R O)) α} {u} {P : α → List Point → Prop}

theorem bind {f : α → Comp _ _ β} {P'} (h : Asks H c u P) (hf : ∀ a u', P a u' → Asks H (f a) u' P') :
    Asks H (c >>= f) u P' := by
  induction c generalizing u with
  | pure a => exact hf a u h
  | query q k ih => cases q; exacts [fun r => ih r (h r), ih _ h]
  | sample p k ih => exact fun b => ih b (h b)

theorem map {f : α → β} {P'} (h : Asks H c u P) (hf : ∀ a u', P a u' → P' (f a) u') :
    Asks H (f <$> c) u P' := h.bind hf

theorem grow (h : Asks H c u P) {u₀} (h₀ : u₀ ⊆ u) : Asks H c u fun a u' => P a u' ∧ u₀ ⊆ u' := by
  induction c generalizing u with
  | pure a => exact ⟨h, h₀⟩
  | query q k ih => cases q; exacts [fun r => ih r (h r) h₀, ih _ h (List.subset_append_of_subset_right _ h₀)]
  | sample p k ih => exact fun b => ih b (h b) h₀

theorem sim {X : Type} {RX : X → Type} {h : ∀ q, σ → Comp _ (SumR RE (R₂ R O)) (RX q × σ)}
    (I : σ → List Point → Prop) (hI : ∀ q s u, I s u → Asks H (h q s) u fun o => I o.2)
    (c : Comp X RX α) {s u} (hs : I s u) : Asks H (c.sim h s) u fun o => I o.2 := by
  induction c generalizing s u with
  | pure a => exact hs
  | query q k ih => exact (hI q s u hs).bind fun o u' ho => ih _ ho
  | sample p k ih => exact fun b => ih b hs
end Asks

abbrev cnt (l : List Triple) (i : ℕ) (t : Bytes) : ℕ := l.countP fun p => (p.1, p.2.1) = (i, t)

/-- The account: own points of uncorrupt keys are read only if given, bought or shown, and what was
bought or owed is covered by the tickets granted. -/
structure Account (val : Triple → Bytes) (b : Notes) (f : Fn) (u : List Point) (bought : List Triple) : Prop where
  read : ∀ i t x, (Index.own i, t, x) ∈ u → i ∈ f.corrupt ∨ (i, t, x) ∈ b.given ∨ (i, t, x) ∈ bought ∨
    ((i, t, x), val (i, t, x)) ∈ b.shown
  won : ∀ p ∈ b.won, p.1 ∈ f.corrupt ∨ p ∈ bought
  nodup : b.won.Nodup
  paid : ∀ i t, i ∉ f.corrupt → f.tickets i t + cnt bought i t + b.debt i t ≤ b.f.tickets i t
  fine : b.excess = false

/-- The notes mirror the books, and the account holds. -/
def Inv (val : Triple → Bytes) (b : Notes) (f : Fn) (u : List Point) : Prop :=
  b.f = { f with tickets := b.f.tickets } ∧ ∃ l, Account val b f u l

variable {val : Triple → Bytes} {M : Model Q R} {W : World Q R O} (X : Simulator M W Leak)
  (hg : ∀ L e u, Asks H (W.gate L e) u fun _ u' => ∀ p ∈ u', p ∈ u ∨ ¬ L p)

theorem asks_read (p : Point) (u) : Asks H (read (W := W) p) u fun y u' => u' = p :: u ∧ y = H (.inr p) :=
  ⟨rfl, rfl⟩
theorem asks_hash (q : Q) (u) : Asks H (hash (W := W) q) u fun _ u' => u' = u := rfl

theorem asks_reads {γ} (g : γ → Point) (l : List γ) (u) :
    Asks H (l.mapM fun a => W.bytes <$> read (W := W) (g a)) u fun ys u' =>
      (∀ p ∈ u', p ∈ u ∨ p ∈ l.map g) ∧ ys = l.map fun a => W.bytes (H (.inr (g a))) := by
  induction l generalizing u with
  | nil => exact ⟨fun p h => .inl h, rfl⟩
  | cons a l ih =>
    rw [List.mapM_cons]
    refine ((asks_read _ u).map (P' := fun y u' => u' = g a :: u ∧ y = W.bytes (H (.inr (g a))))
      fun _ _ h => ⟨h.1, h.2 ▸ rfl⟩).bind ?_
    rintro _ _ ⟨rfl, rfl⟩
    refine (ih _).bind fun _ u' h => ⟨fun p hp => ?_, h.2 ▸ rfl⟩
    rcases h.1 p hp with h | h <;> simp_all
    tauto

include hg in
theorem asks_access (b : Notes) (q) (f : Fn) (u) (h : Inv val b f u) :
    Asks H (access (W := W) q f) u fun o => Inv val b o.2 := by
  obtain ⟨hm, l, h⟩ := h
  rcases q with (e | q | p) | ⟨i, t, x⟩
  · refine (hg _ e u).map fun _ u' k => ⟨hm, l, { h with read := fun i t x hx => ?_ }⟩
    rcases k _ hx with k | k
    exacts [h.read _ _ _ k, .inl (not_not.1 k)]
  · exact (asks_hash q u).map (by rintro _ _ rfl; exact ⟨hm, l, h⟩)
  · simp only [access]
    split_ifs with k
    · exact ⟨hm, l, h⟩
    · refine (asks_read p u).map ?_
      rintro _ _ ⟨rfl, -⟩
      refine ⟨hm, l, { h with read := fun i t x hx => ?_ }⟩
      rcases List.mem_cons.1 hx with rfl | hx
      exacts [.inl (not_not.1 k), h.read _ _ _ hx]
  · simp only [access, Fn.spend]
    split_ifs with k k'
    · refine (asks_read _ u).map ?_
      rintro _ _ ⟨rfl, -⟩
      refine ⟨hm, l, { h with read := fun i t x hx => ?_ }⟩
      rcases List.mem_cons.1 hx with ⟨⟨⟩⟩ | hx
      exacts [.inl k, h.read _ _ _ hx]
    · exact ⟨hm, l, h⟩
    · refine (asks_read _ u).map ?_
      rintro _ _ ⟨rfl, -⟩
      refine ⟨hm, (i, t, x) :: l, fun j t' x' hx => ?_, fun p hp => ?_, h.nodup, fun j t' hj => ?_, h.fine⟩
      · rcases List.mem_cons.1 hx with ⟨⟨⟩⟩ | hx
        · simp
        · exact (h.read _ _ _ hx).imp_right (·.imp_right (·.imp_left (List.mem_cons_of_mem _)))
      · exact (h.won p hp).imp_right (List.mem_cons_of_mem _)
      · have := h.paid j t' hj
        simp only [cnt, List.countP_cons] at this ⊢
        by_cases e : (j, t') = (i, t)
        · cases e; simp at this ⊢; omega
        · simp [e, Ne.symm e] at this ⊢; omega

include hg in
theorem asks_sim (b : Notes) (q) (s : X.σ × Fn) (u) (h : Inv val b s.2 u) :
    Asks H (sim X q s) u fun o => Inv val b o.2.2 :=
  (Asks.sim (Inv val b) (asks_access hg b) _ h).map fun _ _ h => h

theorem Account.audit {b f u l} (hm : b.f.corrupt = f.corrupt) (h : Account val b f u l) (i t) :
    Account val (b.audit i t) f u l := by
  refine { h with fine := ?_ }
  simp only [Notes.audit, h.fine, Bool.false_or, decide_eq_false_iff_not, not_and, not_lt, hm]
  intro hi
  have : cnt b.won i t ≤ cnt l i t := by
    simp only [cnt, List.countP_eq_length_filter]
    refine ((h.nodup.filter _).subperm fun p hp => ?_).length_le
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hp
    refine List.mem_filter.2 ⟨(h.won p h1).resolve_left ?_, h2⟩
    simp only [Prod.mk.injEq, decide_eq_true_eq] at h2
    rwa [h2.1]
  have := h.paid i t hi
  simp only [cnt] at *; omega

variable (S : Scheme Q R Leak) {free : Q → Prop} (v : Bool) (lim : ℕ∞)

theorem Inv.grant {b f u} (h : Inv val b f u) (i t req) :
    Inv val { b with f := b.f.grant S.reqId S.nOut i t req } (f.grant S.reqId S.nOut i t req) u := by
  obtain ⟨hm, l, h⟩ := h
  have e : ∀ a c d, b.f.served S.reqId a c d = f.served S.reqId a c d := fun _ _ _ => by rw [hm]; rfl
  have e' : ∀ a c d, b.f.started S.reqId a c d = f.started S.reqId a c d := fun _ _ _ => by rw [hm]; rfl
  have e'' : b.f.keys = f.keys := by rw [hm]
  simp only [Fn.grant, e, e', e'']
  split_ifs
  · exact ⟨hm, l, h⟩
  · refine ⟨by rw [hm], l, { h with paid := fun j t' hj => ?_ }⟩
    have := h.paid j t' hj
    dsimp only at this ⊢; omega

theorem settle_tickets {f g : Fn} {s : Session} {resp w is} (h : f.settle S.reqId v s resp w = some (is, g)) :
    g = { f with tickets := g.tickets } ∧ (∀ i ∈ is, ∀ k, i = .own k → f.owner s.ref = some k) ∧
    (∀ j t, g.tickets j t ≤ f.tickets j t) ∧ ∀ i, f.owner s.ref = some i → i ∉ f.corrupt →
      f.served S.reqId i s.tag (S.reqId s.req) = false →
      g.tickets i s.tag + is.count (.own i) ≤ f.tickets i s.tag ∧ (v → is.count (.own i) = s.inputs.length) := by
  obtain ⟨ls, _, hgd, hg, rfl⟩ : ∃ ls : List (Option Bytes), ∃ a,
      (guard (ls.length = s.inputs.length ∧ (v → ls.all (· = none))) : Option Unit) = some a ∧
      (match f.owner s.ref with
        | some i => if f.served S.reqId i s.tag (S.reqId s.req) then some f else f.spend i s.tag (ls.count none)
        | none => some f) = some g ∧ ls.map (f.index s.ref) = is := by
    simp only [Fn.settle, Option.bind_eq_bind, Option.pure_def] at h
    split_ifs at h <;> simp only [Option.bind_eq_some_iff] at h <;> obtain ⟨ls, -, a, h1, h⟩ := h <;>
      refine ⟨ls, a, h1, ?_⟩ <;> split at h <;> (try split_ifs at h) <;>
      simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h <;>
      obtain ⟨_, h, rfl, rfl⟩ := h <;> (try subst h) <;> simp [*]
  have hgd : ls.length = s.inputs.length ∧ (v → ls.all (· = none)) := by
    simpa [guard] using hgd
  refine (and_left_comm.1 ⟨?_, ?_⟩)
  · intro i hi k e
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 hi
    cases l <;> cases ho : f.owner s.ref <;> simp_all [Fn.index]
  · cases ho : f.owner s.ref with
    | none => simp [ho] at hg; subst hg; simp
    | some i =>
      simp only [ho, Fn.spend] at hg
      split_ifs at hg with k1 k2 k3 <;> cases hg
      · simp [k1]
      · simp [k2]
      · refine ⟨rfl, fun _ _ => Nat.sub_le .., ?_⟩
        rintro _ ⟨⟩ - -
        have e : (ls.map (f.index s.ref)).count (.own i) = ls.count none := by
          simp only [List.count, List.countP_map]
          exact List.countP_congr fun a _ => by cases a <;> simp [Fn.index, ho]
        refine ⟨by simp [e]; omega, fun hv => e.trans ((List.count_eq_length.2 fun a ha => ?_).trans hgd.1)⟩
        simpa [eq_comm] using List.all_eq_true.1 (hgd.2 hv) a ha

theorem mem_zip_map {A B C D : Type} (f : B → C) (g : A × B → D) {as : List A} {bs : List B} {a b}
    (h : (a, b) ∈ as.zip bs) : (f b, g (a, b)) ∈ (bs.map f).zip ((as.zip bs).map g) := by
  induction as generalizing bs with
  | nil => simp at h
  | cons a' as ih =>
    cases bs with
    | nil => simp at h
    | cons b' bs =>
      rcases List.mem_cons.1 h with ⟨⟨⟩⟩ | h
      exacts [List.mem_cons_self, List.mem_cons_of_mem _ (ih h)]

theorem filter_zip_le {A B : Type} [DecidableEq A] (a : A) (as : List A) (bs : List B) :
    ((as.zip bs).filter (·.1 = a)).length ≤ as.count a := by
  induction as generalizing bs with
  | nil => simp
  | cons a' as ih =>
    cases bs with
    | nil => simp
    | cons b bs =>
      have := ih bs
      by_cases e : a' = a <;> simp [e] <;> omega

include hg in
theorem asks_call (q : Call free) (hq : q.wCheck = 0)
    (hval : ∀ p, val p = W.bytes (H (.inr (.own p.1, p.2)))) (b : Notes) (s : X.σ × Fn) (u) (h : Inv val b s.2 u) :
    Asks H (functionality S X v lim q s) u fun o => Inv val (note S v lim b q o.1) o.2.2 := by
  obtain ⟨x, f⟩ := s
  have hm := h.1
  have ek : b.f.keys = f.keys := by rw [hm]
  rcases q with ⟨q, _⟩ | src | i | i | ⟨i, t, req⟩ | ⟨i, t, x⟩ | _ | ld | ⟨k, t, xs⟩ | ⟨j, resp⟩
  · exact (asks_hash q u).map (by rintro _ _ rfl; exact h)
  · refine (asks_sim X hg b _ _ u h).bind ?_
    rintro ⟨⟨l, k⟩, t, f⟩ u' ⟨hm, l, h⟩
    exact ⟨by simp only [note]; rw [hm], l, { h with }⟩
  · simp only [functionality, note, ek]
    split_ifs
    · exact h
    · obtain ⟨-, l, h⟩ := h
      exact asks_sim X hg _ _ _ u ⟨by rw [hm], l, fun _ _ _ k => (h.read _ _ _ k).imp_left (.tail _),
        fun p k => (h.won p k).imp_left (.tail _), h.nodup,
        fun i t k => h.paid i t fun e => k (.tail _ e), h.fine⟩
  · simp only [functionality]
    split_ifs
    exacts [h, asks_sim X hg _ _ _ u h]
  · simp only [functionality]
    split_ifs
    · exact h
    refine (asks_sim X hg b _ _ u h).bind ?_
    rintro ⟨⟨l, _ | _⟩, t, f⟩ u' h
    · exact h
    refine (asks_sim X hg _ _ _ u' (h.grant S i _ req)).bind ?_
    rintro ⟨resp, t, f⟩ u' ⟨hm, l, h⟩
    exact ⟨by simp only [note, Option.elim]; rw [show b.f.grant .. = _ from hm], l, { h with }⟩
  · simp only [functionality, note, ek]
    split_ifs with k
    · simp only [k]; exact h
    refine (asks_sim X hg b _ _ u h).bind ?_
    rintro ⟨⟨l, _ | _⟩, s⟩ u' h
    · cases f.keys[i]?.join <;> exact h
    refine (asks_read _ u').map ?_
    rintro _ _ ⟨rfl, -⟩
    obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 k
    obtain ⟨hm, l, h⟩ := h
    rw [hr]
    refine ⟨hm, l, { h with read := fun i t x hx => ?_ }⟩
    rcases List.mem_cons.1 hx with ⟨⟨⟩⟩ | hx
    · simp [Notes.record]
    · exact (h.read _ _ _ hx).imp_right (·.imp_left (.tail _))
  · simp [Call.wCheck] at hq
  · refine (asks_sim X hg b _ _ u h).bind ?_
    rintro ⟨⟨l, k⟩, t, f⟩ u' ⟨hm, l, h⟩
    exact ⟨by simp only [note]; rw [hm], l, { h with }⟩
  · have eh : b.f.held[k]?.join = f.held[k]?.join := by rw [hm]
    simp only [functionality, note, eh]
    cases f.held[k]?.join with
    | none => exact ⟨by rw [hm]; rfl, h.2.imp fun _ h => { h with }⟩
    | some ref =>
      refine (asks_sim X hg b _ _ u h).bind ?_
      rintro ⟨⟨l, k⟩, t, f⟩ u' ⟨hm, l, h⟩
      exact ⟨by rw [hm]; rfl, l, { h with }⟩
  · have es : b.f.sessions[j]?.join = f.sessions[j]?.join := by rw [hm]
    have er : b.f.rejected = f.rejected := by rw [hm]
    simp only [functionality, note, es, er]
    cases f.sessions[j]?.join with
    | none => exact h
    | some s =>
      by_cases hl : lim ≤ f.rejected
      · simp only [if_pos hl]; exact h
      simp only [if_neg hl]
      refine (asks_sim X hg b _ _ u h).bind ?_
      rintro ⟨⟨l, w⟩, t, f⟩ u' ⟨hm, l, h⟩
      dsimp only at hm h ⊢
      split
      · exact ⟨by simp only [noteFinish]; rw [hm], l, { h with }⟩
      rename_i is g e
      split_ifs at e
      obtain ⟨e1, e2, e3, e4⟩ := settle_tickets S v e
      refine (asks_reads (fun p : Index × Bytes => (p.1, s.tag, p.2)) _ u').map fun ys u'' ⟨hu, hy⟩ => ?_
      have eo : b.f.owner s.ref = f.owner s.ref := by rw [hm]; rfl
      have ev : ∀ i, Fn.served S.reqId { b.f with sessions := b.f.sessions.set j (some { s with isOpen := false }) }
          i s.tag (S.reqId s.req) = f.served S.reqId i s.tag (S.reqId s.req) := fun _ => by rw [hm]; rfl
      have ec : g.corrupt = f.corrupt := by rw [e1]
      have rd : ∀ i t x, (Index.own i, t, x) ∈ u'' → (Index.own i, t, x) ∈ u' ∨
          (f.owner s.ref = some i ∧ t = s.tag ∧ (Index.own i, x) ∈ is.zip s.inputs) := fun i t x hx =>
        (hu _ hx).imp_right fun k => by
          obtain ⟨⟨a, y⟩, ha, ⟨⟩⟩ := List.mem_map.1 k
          exact ⟨e2 _ (List.of_mem_zip ha).1 _ rfl, rfl, ha⟩
      let b₁ : Notes := { b with f.sessions := b.f.sessions.set j (some { s with isOpen := false }) }
      have main : ∀ (c₀ : Bool) (b₂ : Notes), b₂.f = b₁.f → b₂.given = b.given → b₂.won = b.won →
          b₂.shown = b.shown → b₂.debt = b.debt →
          b₂.excess = b.excess → Inv val (match f.owner s.ref with
            | none => b₂
            | some i =>
              let ps := s.inputs.map (i, s.tag, ·)
              if b₂.f.served S.reqId i s.tag (S.reqId s.req) then
                if c₀ then { b₂ with given := ps ++ b₂.given } else { b₂ with shown := ps.zip ys ++ b₂.shown }
              else if v then
                let d := fun k t => b₂.debt k t + if (k, t) = (i, s.tag) then s.inputs.length else 0
                Notes.audit { b₂ with given := ps ++ b₂.given, debt := d } i s.tag
              else b₂) g u'' := by
        rintro c₀ ⟨_, _, _, _, _, vs, _, wr⟩ rfl rfl rfl rfl rfl rfl
        have m₁ : b₁.f = { g with tickets := b.f.tickets } := by rw [e1]; simp only [b₁]; rw [hm]
        have pd : ∀ i t, i ∉ g.corrupt → g.tickets i t + cnt l i t + b.debt i t ≤ b.f.tickets i t :=
          fun i t k => le_trans (by have := e3 i t; dsimp only at this; omega) (h.paid i t (ec ▸ k))
        have wn : ∀ p ∈ b.won, p.1 ∈ g.corrupt ∨ p ∈ l := ec ▸ h.won
        cases ho : f.owner s.ref with
        | none =>
          refine ⟨m₁, l, fun i t x hx => ?_, wn, h.nodup, pd, h.fine⟩
          exact ec ▸ h.read _ _ _ ((rd _ _ _ hx).resolve_right (by simp [ho]))
        | some i =>
          have rd' : ∀ k t x, (Index.own k, t, x) ∈ u'' → k ∈ g.corrupt ∨
              (k, t, x) ∈ s.inputs.map (i, s.tag, ·) ++ b.given ∨ (k, t, x) ∈ l ∨
              ((k, t, x), val (k, t, x)) ∈ b.shown := fun k t x hx => by
            rcases rd _ _ _ hx with e | ⟨e, rfl, e'⟩
            · exact ec ▸ (h.read _ _ _ e).imp_right (·.imp_left (List.mem_append_right _))
            · cases ho.symm.trans e
              exact .inr (.inl (List.mem_append_left _ (List.mem_map_of_mem (List.of_mem_zip e').2)))
          dsimp only
          split_ifs with c c' c''
          · exact ⟨m₁, l, rd', wn, h.nodup, pd, h.fine⟩
          · refine ⟨m₁, l, fun k t x hx => ?_, wn, h.nodup, pd, h.fine⟩
            rcases rd _ _ _ hx with e | ⟨e, rfl, e'⟩
            · exact ec ▸ (h.read _ _ _ e).imp_right
                (·.imp_right (·.imp_right (List.mem_append_right _)))
            · cases ho.symm.trans e
              exact .inr (.inr (.inr (List.mem_append_left _ (hy ▸ hval _ ▸ mem_zip_map _ _ e'))))
          · refine ⟨m₁, l, ?_⟩
            refine Account.audit ?_ ?_ _ _
            · exact congrArg (·.corrupt) m₁
            refine ⟨rd', wn, h.nodup, fun k t hk => ?_, h.fine⟩
            dsimp only
            split_ifs with e
            · cases e
              have := e4 i ho (ec ▸ hk) ((ev i).symm.trans (by simpa using c))
              have := this.2 c'' ▸ this.1
              have := h.paid i s.tag (ec ▸ hk)
              change _ ≤ b.f.tickets i s.tag
              dsimp only at *; omega
            · exact pd k t hk
          · let n : List Triple := ((is.zip s.inputs).filter (·.1 = .own i)).map fun p => (i, s.tag, p.2)
            refine ⟨m₁, n ++ l, fun k t x hx => ?_, fun p hp => (wn p hp).imp_right (List.mem_append_right _),
              h.nodup, fun k t hk => ?_, h.fine⟩
            · rcases rd _ _ _ hx with e | ⟨e, rfl, e'⟩
              · exact ec ▸ (h.read _ _ _ e).imp_right
                  (·.imp_right (·.imp_left (List.mem_append_right _)))
              · cases ho.symm.trans e
                exact .inr (.inr (.inl (List.mem_append_left _
                  (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨e', by simp⟩, rfl⟩))))
            · rw [cnt, List.countP_append]
              by_cases e : (k, t) = (i, s.tag)
              · cases e
                have a := (e4 i ho (ec ▸ hk) ((ev i).symm.trans (by simpa using c))).1
                have a' := h.paid i s.tag (ec ▸ hk)
                have a'' : cnt n i s.tag ≤ is.count (.own i) :=
                  List.countP_le_length.trans ((List.length_map _).trans_le (filter_zip_le ..))
                change _ ≤ b.f.tickets i s.tag
                dsimp only [cnt] at *; omega
              · have : n.countP (fun p => (p.1, p.2.1) = (k, t)) = 0 := List.countP_eq_zero.2 fun p hp => by
                  obtain ⟨_, -, rfl⟩ := List.mem_map.1 hp
                  simpa using fun a b => e (by rw [a, b])
                rw [this, zero_add]; exact pd k t hk
      simp only [noteFinish, eo]
      by_cases c : (v || s.isOpen && (f.owner s.ref).any fun i => ((i, s.tag, s.req), resp) ∈ b.f.answers) = true
      · simp only [if_pos c]; exact main true _ rfl rfl rfl rfl rfl rfl
      · simp only [if_neg c]; exact main false _ rfl rfl rfl rfl rfl rfl

/-! ### Comparisons as tests -/

variable (H) (bytes : O → Bytes) in
/-- `Asks` for programs with tests; the bit records a test passed at an unread point. -/
def AsksT : Comp (TQ' Q) (TR' R O) α → List Point × Bool → (α → List Point × Bool → Prop) → Prop
  | .pure a, s, P => P a s
  | .query (.inl q) k, s, P => AsksT (k (H q)) (pts q ++ s.1, s.2) P
  | .query (.inr a) k, s, P => AsksT (k (decide (bytes (H (.inr a.1)) = a.2)))
      (s.1, s.2 || (decide (bytes (H (.inr a.1)) = a.2) && decide (a.1 ∉ s.1))) P
  | .sample _ k, s, P => ∀ b, AsksT (k b) s P

namespace AsksT
variable {bytes : O → Bytes} {c : Comp (TQ' Q) (TR' R O) α} {s} {P : α → List Point × Bool → Prop}

theorem bind {f : α → Comp _ _ β} {P'} (h : AsksT H bytes c s P) (hf : ∀ a s', P a s' → AsksT H bytes (f a) s' P') :
    AsksT H bytes (c >>= f) s P' := by
  induction c generalizing s with
  | pure a => exact hf a s h
  | query q k ih => cases q <;> exact ih _ h
  | sample p k ih => exact fun b => ih b (h b)

theorem hit (c : Comp (TQ' Q) (TR' R O) α) (h : s.2 = true) : AsksT H bytes c s fun _ s => s.2 = true := by
  induction c generalizing s with
  | pure a => exact h
  | query q k ih => cases q <;> exact ih _ (by simp [h])
  | sample p k ih => exact fun b => ih b h

theorem sim {X : Type} {RX : X → Type} {h : ∀ q, σ → Comp _ (TR' R O) (RX q × σ)}
    (I : σ → List Point × Bool → Prop) (hI : ∀ q s u, I s u → AsksT H bytes (h q s) u fun o => I o.2)
    (c : Comp X RX α) {s u} (hs : I s u) : AsksT H bytes (c.sim h s) u fun o => I o.2 := by
  induction c generalizing s u with
  | pure a => exact hs
  | query q k ih => exact (hI q s u hs).bind fun o u' ho => ih _ ho
  | sample p k ih => exact fun b => ih b hs

theorem run (h : AsksT H bytes c s P) :
    ∀ o ∈ ((c.sim (tests bytes) s).eval H).support, P o.1 o.2 := by
  induction c generalizing s with
  | pure a => intro o ho; simp at ho; subst ho; exact h
  | query q k ih =>
    intro o ho
    rcases q with q | ⟨p, y⟩ <;>
      simp only [sim_query, tests, askPt, eval_bind, eval_map, eval_ask, PMF.pure_map,
        PMF.pure_bind] at ho <;> exact ih _ h o ho
  | sample p k ih =>
    intro o ho
    simp only [sim_sample, eval_sample, PMF.mem_support_bind_iff] at ho
    obtain ⟨b, -, ho⟩ := ho
    exact ih _ (h b) o ho
end AsksT

/-- A program without tests. -/
def up {RE : Empty → Type} (c : Comp (Empty ⊕ Q ⊕ Point) (SumR RE (R₂ R O)) α) :
    Comp (TQ' Q) (TR' R O) α := liftL (plain c)

theorem Asks.up {bytes : O → Bytes} {RE : Empty → Type} {c : Comp (Empty ⊕ Q ⊕ Point) (SumR RE (R₂ R O)) α} {u P}
    (h : Asks H c u P) (z : Bool) : AsksT H bytes (up c) (u, z) fun a s => P a s.1 ∧ s.2 = z := by
  induction c generalizing u with
  | pure a => exact ⟨h, rfl⟩
  | query q k ih => rcases q with e | q; exacts [e.elim, ih _ h]
  | sample p k ih => exact fun b => ih b (h b)

/-- Tests are answered from the oracle. -/
def erase (bytes : O → Bytes) : ∀ q : TQ' Q, Comp (Q ⊕ Point) (R₂ R O) (TR' R O q)
  | .inl q => ask q
  | .inr (p, y) => (fun o => decide (bytes o = y)) <$> askPt p

theorem fst_tests (bytes : O → Bytes) (c : Comp (TQ' Q) (TR' R O) α) (s) :
    Prod.fst <$> c.sim (tests bytes) s = c.subst (erase bytes) := by
  induction c generalizing s with
  | pure a => rfl
  | query q k ih =>
    rcases q with q | ⟨p, y⟩ <;> exact congrArg (Comp.query _) (funext fun r => ih _ _)
  | sample p k ih => exact congrArg (Comp.sample p) (funext fun b => ih b s)

theorem erase_up (bytes : O → Bytes) {RE : Empty → Type} (c : Comp (Empty ⊕ Q ⊕ Point) (SumR RE (R₂ R O)) α) :
    (up c).subst (erase bytes) = plain c := by
  rw [up, liftL, subst_subst]; exact subst_ask_id _

theorem cost_up {RE : Empty → Type} (c : Comp (Empty ⊕ Q ⊕ Point) (SumR RE (R₂ R O)) α) :
    (up c).Cost (Sum.elim (fun _ => 0) fun _ => 1) 0 := Cost.liftL (Cost.zero _)

variable [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] [Fintype O] [Nonempty O]
  {bytes : O → Bytes} (Y : Simulator M (World.rom Q R bytes) Leak)

/-- A program of the classical ideal world, without its empty effect. -/
noncomputable def pl (c : (World.rom Q R bytes).M.Prog α) : Comp (Q ⊕ Point) (R₂ R O) α := plain c
theorem pl_bind (c : (World.rom Q R bytes).M.Prog α) (f : α → (World.rom Q R bytes).M.Prog β) :
    pl (c >>= f) = pl c >>= fun a => pl (f a) := subst_bind ..
theorem pl_map (f : α → β) (c : (World.rom Q R bytes).M.Prog α) : pl (f <$> c) = f <$> pl c :=
  subst_map ..
theorem pl_sim {X : Type} {RX : X → Type} (h : ∀ q, σ → (World.rom Q R bytes).M.Prog (RX q × σ))
    (c : Comp X RX α) (s : σ) : pl (c.sim h s) = c.sim (fun q s => pl (h q s)) s := subst_sim ..
theorem erase_up' (c : (World.rom Q R bytes).M.Prog α) : (up c).subst (erase bytes) = pl c :=
  erase_up ..

noncomputable def callT : ∀ q : Call free, Y.σ × Fn → Comp (TQ' Q) (TR' R O) (q.Ans R Leak × Y.σ × Fn)
  | .check i tag x y, s => if s.2.keys[i]?.join = none then .pure (([], false), s) else
    up (sim Y (.inr (.permit i tag x.length)) s) >>= fun o =>
    (if o.1.2 then ask (R := TR' R O) (.inr ((.own i, tag, x), y)) else .pure false) >>= fun b : Bool =>
    (fun o => ((o.1, b), o.2)) <$> up (sim Y (.inr (.verdict i tag x.length y.length b)) o.2)
  | q, s => up (functionality S Y v lim q s)

noncomputable def stepT : ∀ q : (M.E ⊕ Q) ⊕ Call free, Notes × Y.σ × Fn →
    Comp (TQ' Q) (TR' R O) (SumR (SumR M.RE R) (Call.Ans R Leak) q × Notes × Y.σ × Fn)
  | .inl q, s => (fun o => (o.1, s.1, o.2)) <$> up (sim Y (.inl q) s.2)
  | .inr q, s => (fun o => (o.1, note S v lim s.1 q o.1, o.2)) <$> callT S v lim Y q s.2

theorem erase_callT (q : Call free) (s) :
    (callT S v lim Y q s).subst (erase bytes) = pl (functionality S Y v lim q s) := by
  cases q
  case check i tag x y =>
    simp only [callT, functionality]
    split_ifs
    · rfl
    · rw [subst_bind, pl_bind, erase_up']
      congr 1; funext o
      split_ifs with c
      · refine Eq.trans ?_ (pl_bind ..).symm
        rw [subst_bind]; congr 1; funext b
        rw [subst_map, erase_up', pl_map]
      · exact (subst_map ..).trans ((congrArg _ (erase_up' _)).trans (pl_map ..).symm)
  all_goals exact erase_up ..

theorem cost_callT (q : Call free) (s) :
    (callT S v lim Y q s).Cost (Sum.elim (fun _ => 0) fun _ => 1) q.wCheck := by
  cases q
  case check i tag x y =>
    simp only [callT]
    split_ifs
    · exact .pure ..
    · refine (cost_up _).bind' (m := 1) (fun o => Cost.bind (n := 1) (m := 0) ?_ fun b => (cost_up _).map _) le_rfl
      split_ifs
      exacts [Cost.ask _, .pure ..]
  all_goals exact cost_up _

theorem asks_stepT (hval : ∀ p, val p = bytes (H (.inr (.own p.1, p.2)))) (q : (M.E ⊕ Q) ⊕ Call free) (s) (u : List Point × Bool) (h : u.2 = true ∨ Inv val s.1 s.2.2 u.1) :
    AsksT H bytes (stepT S v lim Y q s) u fun o u => u.2 = true ∨ Inv val o.2.1 o.2.2.2 u.1 := by
  rcases h with h | h
  · simpa using (AsksT.hit _ h).bind (f := .pure) fun _ _ h => .inl h
  have hg : ∀ L e u, Asks H ((World.rom Q R bytes).gate L e) u fun _ u' => ∀ p ∈ u', p ∈ u ∨ ¬ L p :=
    fun _ e => e.elim
  obtain ⟨b, s⟩ := s
  obtain ⟨u, z⟩ := u
  rcases q with q | q
  · exact ((asks_sim Y hg b _ _ u h).up z).bind fun _ _ h => .inr h.1
  by_cases hq : q.wCheck = 0
  · have : callT S v lim Y q s = up (functionality S Y v lim q s) := by
      cases q <;> first | rfl | simp [Call.wCheck] at hq
    rw [stepT, this]
    exact ((asks_call Y hg S v lim q hq hval b s u h).up z).bind fun _ _ h => .inr h.1
  cases q <;> try exact absurd rfl hq
  rename_i i t x y
  refine AsksT.bind (P := fun o u => u.2 = true ∨ (Inv val b o.2.2 u.1 ∧ (o.1.2 = true → (i, t, x) ∉ b.given → ((i, t, x), y) ∉ b.shown →
    ∀ l, Account val b o.2.2 u.1 l → i ∈ o.2.2.corrupt ∨ (i, t, x) ∈ l))) ?_ ?_
  · simp only [callT]
    split_ifs
    · exact .inr ⟨h, by simp⟩
    refine ((asks_sim Y hg b _ _ u h).up z).bind ?_
    clear h
    rintro o ⟨u, _⟩ ⟨h, rfl⟩
    have fin : ∀ (r z : Bool), (r → val (i, t, x) = y ∧ (z ∨ (Index.own i, t, x) ∈ u)) → AsksT H bytes ((fun o => ((o.1, r), o.2)) <$>
        up (sim Y (.inr (.verdict i t x.length y.length r)) o.2)) (u, z) fun o u => u.2 = true ∨
          (Inv val b o.2.2 u.1 ∧ (o.1.2 = true → (i, t, x) ∉ b.given → ((i, t, x), y) ∉ b.shown →
          ∀ l, Account val b o.2.2 u.1 l → i ∈ o.2.2.corrupt ∨ (i, t, x) ∈ l)) := fun r z hr => by
      refine (((asks_sim Y hg b _ _ u h).grow (List.Subset.refl _)).up z).bind ?_
      rintro o ⟨u', _⟩ ⟨⟨h, hu⟩, rfl⟩
      by_cases c : r = true
      · obtain ⟨e, k | k⟩ := hr c
        exacts [.inl k, .inr ⟨h, fun _ n n' l a => (a.read _ _ _ (hu k)).imp_right
          fun x => (x.resolve_left n).resolve_right (e ▸ n')⟩]
      · exact .inr ⟨h, fun e => absurd e c⟩
    split_ifs
    · exact fin _ _ fun e => ⟨(hval _).trans (of_decide_eq_true e), by
        by_cases k : (Index.own i, t, x) ∈ u <;> simp [e, k]⟩
    · exact fin false _ (by simp)
  · rintro o u (h | ⟨⟨hm, l, h⟩, k⟩)
    · exact .inl h
    refine .inr ?_
    simp only [note]
    split_ifs with c
    · refine ⟨hm, l, ?_⟩
      refine Account.audit ?_ ?_ _ _
      · exact congrArg (·.corrupt) hm
      refine ⟨h.read, fun p hp => ?_, h.nodup.insert, h.paid, h.fine⟩
      rcases List.mem_insert_iff.1 hp with rfl | hp
      exacts [k c.1 c.2.1 c.2.2 l h, h.won p hp]
    · exact ⟨hm, l, h⟩

/-- **One-more unforgeability of the functionality**, for every simulator: the notes show an
excess with probability at most the number of comparisons over the number of values. -/
theorem ideal_excess (hb : Function.Injective bytes) {Z : Env M free Leak α} {n : ℕ}
    (hZ : Calls Z Call.wCheck n) :
    Pr (ideal S Y v lim (notes S v lim Z)) (·.excess = true) ≤ n / Fintype.card O := by
  let _ : ∀ q : Q ⊕ Point, Fintype (R₂ R O q) := by rintro (q | q) <;> infer_instance
  have _ : ∀ q : Q ⊕ Point, Nonempty (R₂ R O q) := by rintro (q | q) <;> infer_instance
  let c := Z.sim (stepT S v lim Y) ({}, Y.init, {})
  have hc : c.Cost (Sum.elim (fun _ => 0) fun _ => 1) n := by
    refine Cost.sim ?_ hZ _
    rintro (q | q) s
    exacts [(cost_up _).map _, (cost_callT ..).map _]
  refine le_trans ?_ (guess_le hb hc)
  have e : ideal S Y v lim (notes S v lim Z) =
      (out (unif _) (c.sim (tests bytes) ([], false)) []).map fun o => o.1.2.1 := by
    rw [ideal_eq, notes, sim_map, sim_wrap]
    refine (rom_run _).trans ?_
    have k : pl (Z.sim (wrapStep S Y v lim fun q b => (fun r => (r, note S v lim b q r)) <$>
        call (RG := Call.Ans R Leak) q) ({}, Y.init, {})) = c.subst (erase bytes) := by
      rw [pl_sim, subst_sim]
      congr 1; funext q s
      rcases q with q | q
      · rw [wrapStep, stepT, subst_map, erase_up', pl_map]
      · rw [wrapStep, stepT, subst_map, erase_callT, sim_map, call, sim_ask, pl_map, pl_map,
          Functor.map_map]; rfl
    rw [← fst_tests bytes c ([], false)] at k
    change out _ (pl _) _ = _
    rw [pl_map, pl_map, pl_map, k]
    simp [out, PMF.map_comp, Function.comp_def]
  rw [e, Pr, PMF.toOuterMeasure_map_apply]
  change Pr _ (fun o : (α × Notes × Y.σ × Fn) × List Point × Bool => o.1.2.1.excess = true) ≤ _
  refine ro_le_of_eval _ fun H _ => Privacy.Pr_mono _ fun o hs ho => ?_
  have := (AsksT.sim (fun s u => u.2 = true ∨ Inv _ s.1 s.2.2 u.1) (asks_stepT S v lim Y fun _ => rfl) Z
    (s := ({}, Y.init, {})) (u := ([], false))
    (.inr ⟨rfl, [], by simp, by simp, by simp, by simp, rfl⟩)).run o hs
  exact this.resolve_right fun ⟨_, _, h⟩ => by simp [h.fine] at ho

end Sylvanite.Final.Uc
