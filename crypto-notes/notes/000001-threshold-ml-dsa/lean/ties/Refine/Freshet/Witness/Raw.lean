import Refine.Freshet.Proof.Raw.Claims
import Refine.Freshet.Whole
/-! # The game on bytes is played and won -/
noncomputable section
namespace Refine.Freshet.Whole.Trio
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Prepare Classical Function
open Refine.RangeKeys.Spec (zeros)
open Refine.RangeKeys.Witness (Reach reach_pure slice_of zeros_len nil_nil)
open Refine.Freshet.Prepare.Witness (one)
variable [Lock]
/-- The run of SoundRun, with its setting and table. -/
theorem sound_run (hw : Refine.RangeKeys.Wide) : ∃ xs s, EndsIn T0 a0 k0 xs s ∧ s.sound ∧ ¬ s.broke ∧ ¬ s.fooled ∧ ¬ s.Twice ∧ ¬ s.found ∧ ¬ s.misled ∧
    ∃ pk M, ∀ i ∉ trio.C, (i, pk, M) ∈ s.finals := by
  obtain ⟨grp, out, s, G, l7, b, h⟩ := opened hw
  obtain ⟨v, p⟩ := silent l7 fun l hl _ _ c => let ⟨_, d, _⟩ := h l hl; nomatch d.symm.trans c
  obtain ⟨_, x0, r0⟩ := h 0 (by decide)
  obtain ⟨_, x1, r1⟩ := h 1 (by decide)
  obtain ⟨_, x2, r2⟩ := h 2 (by decide)
  obtain ⟨_, _, _, a0', b, y0, k0', m0⟩ := vouches G b (by decide) x0 r0
  obtain ⟨_, _, _, a1, b, y1, k1, m1⟩ := vouches G b (by decide) ((m0.1 1 (by decide)).trans x1) r1
  obtain ⟨s₁, _, _, a2, b, y2, k2, m2⟩ := vouches G b (by decide) ((m1.1 2 (by decide)).trans ((m0.1 2 (by decide)).trans x2)) r2
  have l8 := l7.trans (a0'.trans (a1.trans a2))
  have v₁ : s₁.votes = [(κ0, 2, false, M0), (κ0, 1, false, M0), (κ0, 0, false, M0)] := by rw [m2.2.1, m1.2.1, m0.2.1, v]; rfl
  have w (i : Fin 4) (hi : i ≠ 3) : (κ0, i, false, M0) ∈ s₁.votes := by rcases three hi with rfl | rfl | rfl <;> simp [v₁]
  obtain ⟨_, f0, b, n0, d0, e0⟩ := seals G b (by decide) ((m2.1 0 (by decide)).trans ((m1.1 0 (by decide)).trans y0)) k0'
  obtain ⟨_, f1, b, n1, d1, e1⟩ := seals G b (by decide) ((n0.1 1 (by decide)).trans ((m2.1 1 (by decide)).trans y1)) k1
  obtain ⟨s₂, f2, b, n2, d2, e2⟩ := seals G b (by decide) ((n1.1 2 (by decide)).trans ((n0.1 2 (by decide)).trans y2)) k2
  have all := l8.trans (f0.trans (f1.trans f2))
  have same : ∀ e ∈ s₂.votes, e.2.2.2 = M0 := by rw [n2.2.1, n1.2.1, n0.2.1, v₁]; simp
  have plain : s₂.plains = [] := by rw [n2.2.2, n1.2.2, n0.2.2, m2.2.2, m1.2.2, m0.2.2, p]
  have mk := marked all
  obtain ⟨xs, go⟩ := all
  refine ⟨xs ++ [], s₂, (go [] _ (reach_pure _)).fixed, b.sound, b.whole, ?_, ?_,
    fun c => mk.2 c b.tried, b.fair, (one.terms key0).keyFor (trio.view M0), M0, fun i hi => ?_⟩
  · rw [d2, d1, d0]
    rintro (((c | c) | c) | c)
    · simpa [v₁] using (marked l8).1 (.inl c)
    · exact enough w c
    · exact enough (fun i hi => n0.2.1 ▸ List.mem_append_right _ (w i hi)) c
    · exact enough (fun i hi => n1.2.1 ▸ List.mem_append_right _ (n0.2.1 ▸ List.mem_append_right _ (w i hi))) c
  · rintro ⟨_, _, _, _, c, d | ⟨_, ne, d, -⟩⟩
    · exact List.not_mem_nil (plain ▸ d)
    · exact ne ((same _ d).trans (same _ c).symm)
  · rw [e2, e1, e0, k0'.terms, k1.terms, k2.terms]
    rcases three (honest hi) with rfl | rfl | rfl <;> simp
/-- The list, and Hello and Join at the first party. -/
theorem greets_joins (hw : Refine.RangeKeys.Wide) : ∃ keys lives s₀ s₁ s₂ r₀ r₁ r₂, Reach (host T0 a0 k0 (.enrol keys) .start) (r₀, s₀) ∧
    Reach (host T0 a0 k0 (.ask κ0 0 .hello) s₀) (r₁, s₁) ∧ Reach (host T0 a0 k0 (.ask κ0 0 (.join 0 lives)) s₁) (r₂, s₂) ∧ s₂.hall.names κ0 = some (zeros 64) := by
  obtain ⟨keys, grp, hg, en⟩ := enrols hw
  obtain ⟨lives, hv⟩ := slice_of hw (zeros 256) (by rw [zeros_len]; norm_num)
  let s₀ : State trio := { State.start with group := some grp }
  have still (j) : Still (s₀.notes κ0 j) := fun _ _ h => by cases h
  obtain ⟨p, r, e1, e2, go⟩ := host_step (s := s₀) (l := 0) hw hg rfl (by decide) (c := .hello) trivial
    (fun x => for_loud still (fun _ _ => nil_nil) (fun _ _ => nil_nil) _ _ x _) (p := .idle) rfl trivial nofun nofun
  have x1 : p.read = .greeted (greeted0 ((0 : Fin 4).val + 1)) := by
    simp only [Proc.read, step, hello0, next] at e1; exact (Prod.mk.inj e1).1.symm
  obtain ⟨r₁, s₁, a1, a2, a3, a4, -, -, -, a7, a8, a9, -⟩ := closes_reach (s := s₀) (l := 0) (c := .hello) (p := .idle) (p' := p) (r := r) trivial rfl
    (fun _ _ => nil_nil) fun _ _ => nil_nil
  have n1 : s₁.notes κ0 = s₀.notes κ0 := a4.trans (update_eq_self ..)
  have at1 : s₁.hall.pool[0]? = some (0, p) := by rw [a3]; rfl
  have id1 : (s₁.hall.proc κ0 0).read = .idle := by rw [a3]; rfl
  have in1 : s₁.hall.enter Proc.read .idle .gone κ0 0 (.join 0 lives) = p := by simp [Hall.enter, id1, at1, Option.filter]
  obtain ⟨p', r', f1, -, go'⟩ := host_step (s := s₁) (l := 0) hw hg a2 (by decide) (c := .join 0 lives) trivial
    (fun x => for_loud (n1 ▸ still) a8 a9 _ _ x _) in1 e2 (fun _ e => by cases x1.symm.trans e; rfl) fun _ e => nomatch x1.symm.trans e
  obtain ⟨u, hu⟩ := join0 (l := 0)
  have x2 : p'.read = .joined (joined0 ((0 : Fin 4).val + 1)) := by
    rw [x1] at f1; simp only [step, hv, hu, next] at f1; exact (Prod.mk.inj f1).1.symm
  obtain ⟨r₂, s₂, c1, -, c3, -⟩ := closes_reach (s := s₁) (l := 0) (c := .join 0 lives) (p := p) (p' := p') (r := r')
    (by rw [x2]; exact ⟨fun κ h => absurd (Subsingleton.elim ..) h, by rw [a3]; nofun⟩) a7 a8 a9
  refine ⟨keys, lives, s₀, s₁, s₂, _, r₁, r₂, en ▸ reach_pure _, go _ a1, go' _ c1, ?_⟩
  simp only [c3, Hall.leave, id1, at1, Option.mem_def, Option.some.injEq, exists_eq_left', and_self, if_true, x2, update_self]
  rfl

end Refine.Freshet.Whole.Trio
namespace Refine.Freshet.Whole.Raw
open Aeneas Aeneas.Std Common Rust freshet Spec Prepare Classical Function MeasureTheory
open Refine.Nilas (label padOfStream first)
open Refine.Nilas.Code (value)
open Refine.RangeKeys (candidate)
open Refine.RangeKeys.Spec (Vals zeros seedBytes)
open _root_.Freshet
open _root_.Freshet.Dealing (Point)
open Refine.RangeKeys.Witness (Reach reach_pure)
open scoped ENNReal
variable [Lock] {Y : Setting}

theorem seat_all {π t r a k} {s : State Y} {f} (xs) (l : List (Slot Y × Key)) (S : Seats Y) :
    (list (l.map (fun e => .seat e.1 e.2) ++ xs)).serve (host π t r a k) (s, S, f) = (list xs).serve (host π t r a k) (s, l.foldl (fun S e => S.take e.1 e.2) S, f) := by
  induction l generalizing S with
  | nil => rfl
  | cons e l ih => exact ih _
theorem taken (l : List (Slot Y × Key)) : ∀ S : Seats Y, (∀ i j n, S i = some n → S j = some n → i = j) → (l.map (·.1)).Nodup → (l.map (·.2)).Nodup →
    (∀ e ∈ l, S e.1 = none ∧ ∀ j, S j ≠ some e.2) → let S' := l.foldl (fun S e => S.take e.1 e.2) S
    (∀ i j n, S' i = some n → S' j = some n → i = j) ∧ (∀ i n, S i = some n → S' i = some n) ∧ ∀ e ∈ l, S' e.1 = some e.2 := by
  induction l with
  | nil => exact fun S h _ _ _ => ⟨h, fun _ _ => id, fun _ h => by cases h⟩
  | cons e l ih =>
    intro S h n1 n2 free
    obtain ⟨a1, a2⟩ := List.nodup_cons.1 n1; obtain ⟨b1, b2⟩ := List.nodup_cons.1 n2
    have c := free e List.mem_cons_self
    have u : S.take e.1 e.2 = update S e.1 (some e.2) := if_pos c
    obtain ⟨r1, r2, r3⟩ := ih (S.take e.1 e.2) (fun i j n hi hj => by
      rw [u] at hi hj
      by_cases x : i = e.1 <;> by_cases y : j = e.1
      · rw [x, y]
      · rw [x, update_self] at hi; rw [update_of_ne y, ← hi] at hj; exact absurd hj (c.2 j)
      · rw [y, update_self] at hj; rw [update_of_ne x, ← hj] at hi; exact absurd hi (c.2 i)
      · rw [update_of_ne x] at hi; rw [update_of_ne y] at hj; exact h i j n hi hj) a2 b2 fun e' he => by
      rw [u, update_of_ne fun d => a1 (List.mem_map.2 ⟨e', he, d⟩)]
      refine ⟨(free e' (List.mem_cons_of_mem _ he)).1, fun j d => ?_⟩
      by_cases y : j = e.1
      · rw [y, update_self] at d; exact b1 (List.mem_map.2 ⟨e', he, (Option.some.inj d).symm⟩)
      · rw [update_of_ne y] at d; exact (free e' (List.mem_cons_of_mem _ he)).2 j d
    exact ⟨r1, fun i n d => r2 i n (take_keeps d), fun e' he => (List.mem_cons.1 he).elim (fun d => by rw [d]; exact r2 _ _ (by rw [u, update_self])) (r3 e')⟩

omit [Lock] in
/-- **Witness.** On some bytes, from empty seats, four parties, one of them corrupt, play one seated session to a finalize vote of each honest party, while all links
hold and no mark of a win is set. In this setting an adversary that takes a seat and makes one call on bytes meets the counts, and so does one
whose call is played as a guess. -/
theorem lives (hw : Refine.RangeKeys.Wide) [Lock] : ∃ (Y : Setting) (t : Y.Table) (r : Spot → Block) (a : Rho × Mat) (k : Pairs Y) (xs : List (Move Y)) (e : Stage Y),
    Y.Ok ∧ Y.s.n = 4 ∧ (∀ i, k i ∈ Y.keygen.support) ∧ (∀ y, Fits Y y (r y)) ∧
      Runs (fun O => reading O (hash (Y := Y) r O)) t r a k xs (.start, fun _ => none, True) e ∧ Seated e ∧ e.1.sound ∧ ¬ e.1.broke ∧ ¬ e.1.fooled ∧
      ¬ e.1.Twice ∧ ¬ e.1.found ∧ ¬ e.1.misled ∧ (∃ pk M, ∀ i ∉ Y.C, (i, pk, M) ∈ e.1.finals) ∧
      ∀ i o, Counted (Y := Y) (fun _ => .ask (.seat i (.inl 0)) fun _ => .ask (.hash ([], [])) fun _ => .ret o) 0 1 0 0 ∧
        let A : Blind Y := fun _ => .ask (.inr (label "freshet/dealer", [])) fun _ => .ret o
        ∀ G, Counted (sees G A) 0 0 0 1 ∧ ∀ j, ¬ (sees G A j).Calls Move.isGuess 0 := by
  obtain ⟨xs, s, run, rest⟩ := Trio.sound_run hw
  have ok := Trio.trio_ok hw
  let z (tb : Bytes) : Point Trio.trio.G := .g (.table (.ofFn (0 : Dig) ++ tb) (Trio.trio.G.ents Trio.κ0 (entriesIn Trio.trio tb)))
  let n : Dig := fix 64 ((s.hall.names Trio.κ0).getD [])
  let L := (Finset.univ.filter fun x : Key => ∃ y, x = .inr y ∧ y.1.take 1 = le 1 4).toList
  let l : List (Slot Trio.trio × Key) := (.inl Trio.κ0, .inl n) :: L.map fun x => (.inr (z ((x.elim List.ofFn Subtype.val).drop 1)), x)
  have mem {x} : x ∈ L ↔ ∃ y, x = .inr y ∧ y.1.take 1 = le 1 4 := by simp only [L, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
  obtain ⟨inj, -, at'⟩ := taken l (fun _ => none) (fun _ _ _ h => by cases h) (by
      simp only [l, List.map_cons, List.map_map, List.nodup_cons, List.mem_map, comp, reduceCtorEq, and_false, exists_false, not_false_eq_true, true_and]
      refine (Finset.nodup_toList _).map_on fun x hx x' hx' e => ?_
      obtain ⟨y, rfl, a⟩ := mem.1 hx; obtain ⟨y', rfl, a'⟩ := mem.1 hx'
      have := List.append_cancel_left (Views.GIn.table.inj (Point.g.inj (Sum.inr.inj e))).1
      exact congrArg _ (Subtype.ext (by rw [← List.take_append_drop 1 y.1, ← List.take_append_drop 1 y'.1, a, a']; exact congrArg _ this))) (by
      simp only [l, List.map_cons, List.map_map, List.nodup_cons]
      refine ⟨fun h => ?_, (Finset.nodup_toList _).map_on fun _ _ _ _ e => e⟩
      obtain ⟨x, hx, e⟩ := List.mem_map.1 h
      obtain ⟨y, rfl, -⟩ := mem.1 hx; cases e) fun _ _ => ⟨rfl, fun _ h => by cases h⟩
  generalize hS : l.foldl (fun S e => Seats.take S e.1 e.2) (fun _ => none) = S at inj at'
  have one (κ : Fin Trio.trio.U) : κ = Trio.κ0 := Subsingleton.elim (α := Fin 1) ..
  have nm (κ) : S.name κ = some n := one κ ▸ name_some.2 (at' _ List.mem_cons_self)
  obtain ⟨t, r, fit, eT⟩ := bytes_for ok inj Trio.T0
  obtain ⟨c, id', len, fair⟩ := code_all ok (t := t) (r := r) (fun κ => by rw [nm]; nofun) xs _ _ True well_start (fun _ _ h => by cases h) (eT ▸ run)
  have st : Seated (s, S, c) := ⟨fun κ x hx => by
      rw [nm, one κ] at *; exact congrArg some (by simp only [n, show s.hall.names _ = _ from hx]; exact ofFn_fix _ _ (len _ x hx)), fair (fun s x w => by
    unfold Claimed; split
    swap; · trivial
    next κ j req columns =>
    intro grp hg x hx tn O rq m keys hk hl y
    obtain ⟨gd, -, ses⟩ := (w.2 grp hg).2.2.2 κ j
    have sh := (ses x.session (hx ▸ rfl)).2
    have ⟨xo, xd⟩ : x.Ok (groupOf Trio.trio Trio.a0 grp) ∧ x.digest.length = 64 := by
      generalize s.hall.proc κ j = p at gd hx
      cases p <;> cases hx
      next u => exact ⟨gd.2.1, (bytes_length _).trans u.digest.property⟩
    have short : y.length ≤ 2 ^ 24 := table_short ok rfl xo sh xd (by
      cases e : x.plan.keys O _ x.session.sid x.sorted x.digests rq <;> rw [e] at hk <;> cases hk; rfl) hl
    have f : form κ [] [] 0 (z (y.drop 1)) = some ("freshet/table", y) := by rw [one κ]; exact form_at ..
    refine ⟨_, by rw [eT]; cases tn.plan <;> exact f, table_place (x := ⟨y, short⟩) f ?_⟩
    exact at' (_, .inr ⟨y, short⟩) (List.mem_cons_of_mem _ (List.mem_map.2 ⟨.inr ⟨y, short⟩, mem.2 ⟨_, rfl, rfl⟩, rfl⟩))) trivial⟩
  obtain ⟨H, names, fin⟩ := on_bytes ok id' st
  exact ⟨_, t, r, _, _, l.map (fun e => .seat e.1 e.2) ++ xs.map .code, ({ s with hall := H }, S, True), ok, rfl, Trio.k0_drawn, fit,
    by rw [Runs, seat_all, hS]; exact fin, ⟨fun κ x hx => st.1 κ x (names ▸ hx), trivial⟩, rest.1, rest.2.1, rest.2.2.1, rest.2.2.2.1, rest.2.2.2.2.1,
    rest.2.2.2.2.2.1, rest.2.2.2.2.2.2, fun _ _ => ⟨fun _ => ⟨⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩,
      ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, by simp [NamesAtMost, Move.session]⟩, fun G => by
      have e (o j) : sees (Y := Trio.trio) G (fun _ => .ask (.inr (label "freshet/dealer", [])) fun _ => .ret o) j = .ask (.code (.guess [])) fun _ => .ret o := by
        show Prog.bind (opens G (.inr (label "freshet/dealer", []))) _ = _
        rw [opens, Raw.names, if_pos rfl]; rfl
      simp only [Counted, e]
      exact ⟨fun _ => ⟨⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, by simp [NamesAtMost, Move.session, Whole.Move.session]⟩,
        fun _ h => absurd h.1 (Nat.not_succ_le_zero 0)⟩⟩⟩
omit [Lock] in
/-- **Witness.** With one number for sessions, a party greets while no seat is taken, the adversary then seats the name, and the party joins under it.
The stand-in for the hash gives the name zero, so this shows the order of the moves alone. -/
theorem greetsFirst (hw : Refine.RangeKeys.Wide) [Lock] : ∃ (Y : Setting) (t : Y.Table) (r : Spot → Block) (a : Rho × Mat) (k : Pairs Y) (keys lives : Slice U8)
    (κ : Fin Y.U) (l : Party Y) (n : Dig) (e : Stage Y), Y.Ok ∧ Y.U = 1 ∧ (∀ i, k i ∈ Y.keygen.support) ∧ (∀ y, Fits Y y (r y)) ∧
      Runs (fun O => reading O (hash (Y := Y) r O)) t r a k [.code (.enrol keys), .code (.ask κ l .hello), .seat (.inl κ) (.inl n), .code (.ask κ l (.join 0 lives))]
        (.start, fun _ => none, True) e ∧ Seated e ∧ e.1.hall.names κ = some (.ofFn n) := by
  obtain ⟨keys, lives, s₀, s₁, s₂, r₀, r₁, r₂, h₀, h₁, h₂, nm⟩ := Trio.greets_joins hw
  have ok := Trio.trio_ok hw
  obtain ⟨inj, -, at'⟩ := taken (Y := Trio.trio) [(.inl Trio.κ0, .inl 0)] (fun _ => none) (fun _ _ _ h => by cases h) (by simp) (by simp) fun _ _ => ⟨rfl, fun _ h => by cases h⟩
  generalize hS : List.foldl (fun (S : Seats Trio.trio) (e : Slot Trio.trio × Key) => Seats.take S e.1 e.2) (fun _ => none) _ = S at inj at'
  have seat : S.name Trio.κ0 = some 0 := name_some.2 (at' _ List.mem_cons_self)
  have z : zeros 64 = List.ofFn (0 : Dig) := (List.ofFn_const 64 0).symm
  obtain ⟨t, r, fit, eT⟩ := bytes_for ok inj Trio.T0
  have one : Runs id t r Trio.a0 Trio.k0 [.code (.enrol keys), .code (.ask Trio.κ0 0 .hello), .seat (.inl Trio.κ0) (.inl 0), .code (.ask Trio.κ0 0 (.join 0 lives))]
      (.start, fun _ => none, True) (s₂, S, (True ∧ True) ∧ True) := by
    refine Reach.fixed (.bind (a := (r₀, s₀, fun _ => none, True ∧ True)) (.bind h₀ (reach_pure _)) (.bind (a := (r₁, s₁, fun _ => none, True ∧ True)) ?_
      (.bind (a := ((), s₁, S, True ∧ True)) (hS ▸ reach_pure _) (.bind (a := (r₂, s₂, S, (True ∧ True) ∧ True)) ?_ (reach_pure _)))))
    · rw [greets _ _ _ _ _ _ Trio.T0]; exact .bind h₁ (reach_pure _)
    · rw [host, shut, if_neg (by rw [seat]; nofun), eT]; exact .bind h₂ (reach_pure _)
  have st : Seated (s₂, S, (True ∧ True) ∧ True) := ⟨fun κ x hx => by
    obtain rfl : κ = Trio.κ0 := Subsingleton.elim (α := Fin 1) ..
    rw [seat]; exact congrArg some (z.symm.trans (Option.some.inj (nm.symm.trans hx))), ⟨trivial, trivial⟩, trivial⟩
  obtain ⟨H, names, fin⟩ := on_bytes ok one st
  exact ⟨_, t, r, _, _, keys, lives, Trio.κ0, 0, 0, _, ok, rfl, Trio.k0_drawn, fit, fin, ⟨fun κ x hx => st.1 κ x (names ▸ hx), trivial⟩, by rw [← z, ← nm, ← names]⟩
omit [Lock] in
/-- **Control.** If identity keys bind nothing, a card of the adversary's own wins on all bytes once the list is named, while all links hold. -/
theorem ownCardWins (hw : Refine.RangeKeys.Wide) [Lock] : ∃ (Y : Setting) (t : Y.Table) (a : Rho × Mat) (k : Pairs Y) (keys : Slice U8) (s : State Y) (o : Code.Output),
    Y.Ok ∧ (∀ i, k i ∈ Y.keygen.support) ∧ (∀ r, Runs (fun O => reading O (hash (Y := Y) r O)) t r a k [.code (.enrol keys)] (.start, fun _ => none, True) (s, fun _ => none, True)) ∧
      Seated (s, fun _ => none, True) ∧ s.sound ∧ ¬ s.broke ∧
      Forged t a o s := by
  obtain ⟨Y, T, a, k, keys, s, o, ok, hk, -, run, h1, h2, -, -, -, -, win⟩ := Main.ownCardWins hw
  change _ ∈ (Common.fixed _ (Prog.bind _ _)).support at run
  rw [Refine.Nilas.Code.fixed_bind, PMF.mem_support_bind_iff] at run
  obtain ⟨e, e1, e2⟩ := run
  cases (PMF.mem_support_pure_iff ..).1 e2
  refine ⟨Y, T, a, k, keys, e.2, o, ok, hk, fun r => ?_, ⟨fun κ x hx => ?_, trivial⟩, h1, h2, win⟩
  · change _ ∈ (Common.fixed _ (Prog.bind _ _)).support
    rw [Refine.Nilas.Code.fixed_bind, PMF.mem_support_bind_iff]
    exact ⟨(e.1, e.2, fun _ => none, True), (Fix.map ..).symm ▸ (PMF.mem_support_map_iff ..).2 ⟨e, e1, by simp [Claimed]⟩, (PMF.mem_support_pure_iff ..).2 rfl⟩
  · rw [(serve_names (π := id) (T := T) (.enrol keys) e e1 κ).2 nofun] at hx; cases hx

end Refine.Freshet.Whole.Raw
