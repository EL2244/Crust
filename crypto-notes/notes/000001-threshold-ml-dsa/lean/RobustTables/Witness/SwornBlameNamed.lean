import RobustTables.Statement.Sworn.Blame
import RobustTables.Witness.SwornRunFirst
import RobustTables.Proof.Sworn.Fits

/-! # A false row gets the verdict against it

The clerk of the coordinator runs steps 3 and 4 of an account against the honest holders, under fixed oracles, streams and keys. The theorems start from a record that equals the whole
front of the holders, which no run of the network meets, so they test the code of the verdict alone. -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open RobustTools (Checks Accounting Lies veil only)
open RobustTables.Sworn (Fns Keys low more keysIn worldOf statementOf handOf)
open RobustTables.Sworn.Blinding (routes)
open Giving
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C C' : Finset p.Party} {α β : Type} {Q : ℕ} {key : Key} {g : Fns Y C} {t : Y.Streams C} {ε : ℝ}

variable (g) in
/-- The parts `m` with the coins of their chain. -/
def heard (m : List (Y.accounting C).Part) : ℕ → Y.Dg → (Y.accounting C).Talk → (Y.accounting C).Talk
  | 0, _, u => u
  | n + 1, d, u => let e := m.getD u.length 0; let a := more g (.step (u.length + 1) d e); heard m n a.1 (u ++ [(e, a.2)])
variable (g) in
/-- The summary that the clerk forms. -/
def formed (F : X.Front) (j : p.Party) (c : X.Fore ⊕ X.Aft) (m : List (Y.accounting C).Part) : Y.Summary C :=
  let S := statementOf Y (routes g) F j c; let st := more g (.name j c)
  ⟨j, sourcesOf c, st, S, heard g m (Checks.depth (G := (Y.accounting C).toChecks) S + 2) st [], fun _ => [], fun _ => (0, 0)⟩

namespace Naming
variable {s : X.State} {O : Y.Oath C} {b : Keys Y}
theorem length_heard (m n d u) : (heard g m n d u).length = u.length + n := by
  induction n generalizing d u with
  | zero => rfl
  | succ n ih => rw [heard, ih]; simp; omega
variable (C' Q key g t s O b) in
/-- The code gives the value `v` and changes nothing. -/
def Gives (A : Y.Player C α) (v : α) : Prop := Ends C' Q key g t (fun a u b' => a = v ∧ u = (s, O) ∧ b' = b) A (s, O) b
theorem Gives.seq {A : Y.Player C α} {v} (h : Gives C' Q key g t s O b A v) {f : α → Y.Player C β} {P} (nx : Ends C' Q key g t P (f v) (s, O) b) :
    Ends C' Q key g t P (A >>= f) (s, O) b := ends_then h fun _ _ _ ⟨e, e', e''⟩ => e ▸ e' ▸ e'' ▸ nx
theorem Gives.map {A : Y.Player C α} {v} (h : Gives C' Q key g t s O b A v) (f : α → β) : Gives C' Q key g t s O b (f <$> A) (f v) := by
  rw [← bind_pure_comp]; exact h.seq (ends_pure ⟨rfl, rfl, rfl⟩)
theorem gives_each {n : ℕ} {f : Fin n → Y.Player C α} {v : Fin n → α} (h : ∀ i, Gives C' Q key g t s O b (f i) (v i)) : Gives C' Q key g t s O b (each n f) v := by
  induction n with
  | zero => exact ends_pure ⟨Subsingleton.elim _ _, rfl, rfl⟩
  | succ n ih => rw [each_succ]; exact (h 0).seq ((ih fun i => h i.succ).seq (ends_pure ⟨Fin.cons_self_tail v, rfl, rfl⟩))
theorem gives_ask (z : Y.More C) : Gives C' Q key g t s O b (Ledger.does (.ask z)) (more g z) := ends_call (.ask z) fun y hy => by
  obtain ⟨u, hu, rfl⟩ := mem_lawWith_map.1 hy
  obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 hu
  rw [bench_port, show fixed g ((truePorts key s).extra (.inl z)) = .pure (more g z) from rfl, PMF.pure_map, PMF.mem_support_pure_iff] at hv
  rw [hv]; exact ⟨rfl, rfl, rfl⟩
theorem gives_keys : Gives C' Q key g t s O b (Ledger.does .keys) fun j => (b.key j).1 := ends_call .keys fun y hy => by
  obtain ⟨u, hu, rfl⟩ := mem_lawWith_map.1 hy
  obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 hu
  rw [service, bench_lift, own, lawWith_call, desk_right] at hv
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hv
  rw [mem_lawWith_pure.1 hw]; exact ⟨rfl, rfl, rfl⟩
theorem gives_statement (j c) : Gives C' Q key g t s O b
    (passed (statement (fun z => Firm.play (.ask z)) (fun z => Firm.play (.late (.ask z))) s.1 j c)) (some (statementOf Y (routes g) s.1 j c)) := by
  have one {x : X.Move} (hx : ¬ Gone x) (e : trimmed x = x) (φ : x.Reply → Y.Statement) {v} (h : fixed (routes g) (move C C' Q key x s) = .pure (v, s)) :
      Gives C' Q key g t s O b (passed (φ <$> Firm.play x)) (some (φ v)) := by
    have z : passed (Y := Y) (C := C) (φ <$> Firm.play x) = Option.map φ <$> Ledger.does (.move x) :=
      congrArg (Prog.ask _) (funext fun r => by cases r <;> rfl)
    rw [z]
    refine Gives.map (v := some v) (ends_call (.move x) fun y hy => ?_) _
    have := mem_move hx hy
    revert this
    generalize trimmed x = x' at e
    subst e
    rintro ⟨r, hr, a, a', a''⟩
    rw [h, PMF.mem_support_pure_iff] at hr
    subst hr
    exact ⟨eq_of_heq a, a', congrArg Prod.fst a''⟩
  rcases c with (_ | _) | _ | _
  · exact one (x := .ask _) id rfl _ rfl
  · exact ends_pure ⟨rfl, rfl, rfl⟩
  · exact one (x := .late (.ask (.lanes ..))) id rfl _ rfl
  · exact one (x := .late (.ask (.weights _))) id rfl _ rfl
theorem gives_talk {S : Y.Statement} (far : Far g S) (m : List (Y.accounting C).Part) (n d) (u : (Y.accounting C).Talk)
    (old : ∀ y ∈ u, ∃ r d e, y.2 = (more g (.step r d e)).2) : Gives C' Q key g t s O b (Checks.talk (G := (Y.accounting C).toChecks) S
      (fun r d e => Ledger.does (.ask (.step r d e))) (fun u => pure (m.getD u.length 0)) n d u) (some (heard g m n d u)) := by
  induction n generalizing d u with
  | zero => exact ends_pure ⟨rfl, rfl, rfl⟩
  | succ n ih =>
    have new : ∀ y ∈ u ++ [(m.getD u.length 0, (more g (.step (u.length + 1) d (m.getD u.length 0))).2)], ∃ r d e, y.2 = (more g (.step r d e)).2 := fun y hy =>
      (List.mem_append.1 hy).elim (old y) fun k => by rw [List.mem_singleton.1 k]; exact ⟨_, _, _, rfl⟩
    rw [Checks.talk, pure_bind]
    refine (gives_ask (.step ..)).seq ?_
    rw [if_neg]
    · exact ih _ _ new
    rintro ⟨c, i, lt, hi, k⟩
    rcases far c with z | z
    · rw [z] at lt; exact Nat.not_lt_zero _ lt
    · obtain ⟨r, d, e, a⟩ := new _ (List.getElem_mem hi)
      rw [Checks.coin, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some, a] at k
      exact z r d e k
theorem gives_answer {l} (hl : l ∉ C) {k} (fix : O.fixed = some k) {z : Y.Summary C} {σ} (named : Y.Stands s.1 z.sources)
    (valid : Checks.Valid (G := (Y.accounting C).toChecks) z.claim) (straight : Checks.Straight (G := (Y.accounting C).toChecks) z.claim)
    (len : z.talk.length = Checks.depth (G := (Y.accounting C).toChecks) z.claim + 2)
    (ok : Y.Γ.checks (b.key z.prover).1 (Y.code (.summary z.prover (more g (.summary z)))) σ) :
    Gives C' Q key g t s O b (Ledger.does (.answer l z σ)) (some (RobustTools.Veiling.answer t.2 z.prover (more g (.summary z)) l
      (z.points C' k.2 (worldOf key (routes g) (keysIn g) s.1 s.2.2 z.sources k.1) (more g (.summary z)) t.1 l))) := ends_call (.answer l z σ) fun y hy => by
  obtain ⟨u, hu, rfl⟩ := mem_lawWith_map.1 hy
  obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 hu
  simp only [answering, fix, Option.elim_some] at hv
  rw [if_pos ⟨hl, named, valid, straight, len⟩, port_seq g t (v := more g (.summary z)) rfl, lawWith_seq, bench_check, PMF.pure_bind] at hv
  dsimp only at hv
  rw [if_pos ⟨ok, fun e => e.1⟩, port_seq g t (x := (truePorts key s).world z.sources k.1) (fixed_world s z.sources k.1)] at hv
  obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hv
  rw [act, own, lawWith_call] at hw
  rw [(PMF.mem_support_pure_iff _ _).1 hw]; exact ⟨rfl, rfl, rfl⟩
/-- The honest holders form a quorum, and the quorum that is taken gives the true values. -/
theorem quorum_true (fine : X.Fine C C' ε) {a : p.Party → Option Y.Vals} {w : p.Party → Y.Vals} (lies : ∀ c, Lies (Y.points c) Set.univ p.f (w · c))
    (h : ∀ l ∉ C, a l = some (w l)) : let y l := (a l).getD 0; let T := quorum a fun T => ∀ c, Fits (Y.points c) T (y · c)
      T ≠ ∅ ∧ ∀ l c, valueAt (Y.points c) ((Y.points c).x l) T (y · c) = w l c := by
  intro y T
  have hC : #C ≤ p.f := (card_le_card fine.sub).trans fine.card.le
  have e (c : Ring) : ∀ l ∉ C, y l c = w l c := fun l hl => by simp only [y, h l hl, Option.getD_some]
  have v (c l) := RobustTools.Proof.verdict _ _ (Y.points c) p.f C _ _ (w · c) (y · c) hC ((lies c).sharesAt (Set.mem_univ l)) (e c)
  have some : ∃ T : Finset p.Party, 2 * p.f + 1 ≤ #T ∧ (∀ l ∈ T, a l ≠ none) ∧ ∀ c, Fits (Y.points c) T (y · c) := by
    refine ⟨Cᶜ, by rw [card_compl, Fintype.card_fin, fine.ok.holders.1]; omega, fun l hl => by simp [h l (mem_compl.1 hl)], fun c => ?_⟩
    obtain ⟨q, d, u⟩ := lies c
    exact ⟨_, q, d, rfl, fun l hl => (u l trivial).trans (e c l (mem_compl.1 hl)).symm⟩
  have eT : T = some.choose := dif_pos some
  obtain ⟨big, -, fit⟩ := eT ▸ some.choose_spec
  refine ⟨fun z => by rw [z] at big; simp at big, fun l c => ?_⟩
  obtain ⟨_, q, d, -, u⟩ := fit c
  rw [← ((v c l).1 T q big d u).1]
  exact Points.Shares.interpolate (S := T) ⟨q, d, rfl, u⟩ subset_rfl (by omega)
end Naming
open Naming

/-- **A false row gets the verdict against it.** Let the known streams and the items of the claim be named, let no coin meet a node, and let the signature of the corrupt prover pass.
If a row is not zero on its true points and the message is not one of the lucky ones, the verdict is against it, whatever the cheaters answer, and only cheaters are noted as silent or off. -/
theorem false_row_named (fine : X.Fine C C' ε) (ok : Y.Ok C) (g : Fns Y C) (t : Y.Streams C) (b : Keys Y) (Z : Y.Cheats C) (N : Y.Net Z.σ) (s : X.State) (O : Y.Oath C)
    {j k} (c : X.Fore ⊕ X.Aft) (m : List (Y.accounting C).Part × Y.Γ.Sig) (hj : j ∈ C) (fix : O.fixed = some k) (front : N.front = s.1)
    (named : Y.Stands s.1 (sourcesOf c)) : let z := formed g s.1 j c m.1; let G := (Y.accounting C).toChecks
      let h := withKnown k.2 j z.st z.claim j (handOf Y C' (worldOf key (routes g) (keysIn g) s.1 s.2.2 z.sources k.1) j)
      Far g z.claim → Y.Γ.checks (b.key j).1 (Y.code (.summary j (more g (.summary z)))) m.2 →
      (∃ r, ¬ (z.claim r).Holds ((z.claim r).wires (h r) (Checks.said (G := G) z.talk r 0))) → ¬ Checks.Fooled (G := G) z.claim z.talk h →
      ∀ y ∈ (run C' Q key g t (verdict Z j c m N) (s, O) b).support, y.1.1.1 = some False ∧ y.1.1.2.off ⊆ N.off ∪ C := by
  intro z G h far signs ⟨r, wrong⟩ caught
  obtain ⟨valid, straight, -⟩ := Sworn.shapes p X Y C C' ε (routes g) s.1 j c fine ok
  have len : z.talk.length = Checks.depth (G := G) z.claim + 2 := (length_heard ..).trans (zero_add _)
  obtain ⟨-, f₂, -, f₄⟩ := Sworn.fits p X Y C C' ε k.2 fine ok
  let W := worldOf key (routes g) (keysIn g) s.1 s.2.2 z.sources k.1
  let w (l : p.Party) : Y.Vals := RobustTools.Veiling.answer t.2 j (more g (.summary z)) l (z.points C' k.2 W (more g (.summary z)) t.1 l)
  have lies (c) : Lies (Y.points c) Set.univ p.f (w · c) := ((f₂ z W _ t.1 straight).1 c).add (RobustTools.Proof.lies_veil _ _ _ _ _)
  have own : w j r = Checks.delta (G := G) z.claim z.talk r (h r) := by
    obtain ⟨u, u₀, e⟩ := f₄ j z.sources z.st z.claim z.talk W (more g (.summary z))
    obtain ⟨q, -, a, a'⟩ := u₀ r
    show z.points C' k.2 W _ t.1 j r + veil _ _ j _ j = _
    rw [RobustTools.Proof.veil_self, add_zero]
    refine (e t.1 j r).trans ?_
    rw [Sworn.Fitting.masked_mem _ _ _ _ hj, show u j r = 0 from (a' j trivial).symm.trans a, add_zero]
  show Ends C' Q key g t (fun (y : Option Prop × Y.Net Z.σ) _ _ => y.1 = some False ∧ y.2.off ⊆ N.off ∪ C) _ _ _
  rw [verdict, front, if_neg (not_not.2 named)]
  refine ((gives_statement j c).map _).seq ((gives_ask (.name j c)).seq ((gives_talk far m.1 _ _ [] nofun).seq ?_))
  refine (gives_ask (.summary z)).seq (gives_keys.seq ?_)
  rw [if_pos signs, gather, LawfulMonad.bind_assoc]
  refine (gives_each (v := fun l => if l ∈ univ \ C then some (w l) else none) fun l => ?_).seq ?_
  · split
    · next hl => exact gives_answer (z := z) (mem_sdiff.1 hl).2 fix named valid straight len signs
    · exact ends_pure ⟨rfl, rfl, rfl⟩
  rw [LawfulMonad.bind_assoc]
  refine ends_then (T := fun x _ _ => x.2.off = N.off) ?_ fun x _ _ off => ?_
  · rw [Ledger.tell, ← bind_pure_comp]
    exact ends_then (T := fun _ _ _ => True) (fun _ _ => trivial) fun _ _ _ _ => ends_pure rfl
  rw [LawfulMonad.pure_bind]
  obtain ⟨met, right⟩ := quorum_true fine lies (a := fun l => if l ∈ univ ∩ C then x.1 l else if l ∈ univ \ C then some (w l) else none) fun l hl => by simp [hl]
  refine ends_pure ⟨?_, union_subset_union off.subset fun l hl => ?_⟩
  · dsimp only
    rw [if_neg met]
    exact congrArg _ (eq_false fun all => caught ⟨valid, len, r, wrong, own.symm.trans ((right j r).symm.trans (all r))⟩)
  · by_contra n
    refine (mem_filter.1 hl).2.elim (fun z => by simp [n] at z) fun z => z (funext fun c => ?_)
    exact Eq.trans (by simp [n]) (right l c).symm
/-- The weights of all rows over the field of keys are 1. -/
def Ones (g : Fns Y C) : Prop := ∀ r d e, ((more g (.step r d e)).2 .key).1 = (1, 1)
theorem ones_met (g : Fns Y C) : ∃ g' : Fns Y C, low g' = low g ∧ Ones g' :=
  ⟨fun | .inr (.inl (.step _ d _)) => (d, 1) | z => g z, rfl, fun _ _ _ => rfl⟩
/-- **At a point.** After the run that names a batch and takes the honest preparer `l` to single keys, the corrupt holder `j` claims its points of the keys with 1 added at one place.
Under weights of 1 it has a signature that passes on any parts, and the verdict is against it. -/
theorem false_keys_named (fine : X.Fine C C' ε) (ok : Y.Ok C) {δ : ℝ} (signs : Ledger.Signs Y.Γ δ) (small : δ < 1) (hk : KeyTest key.2) (g : Fns Y C) (ones : Ones g)
    (t : Y.Streams C) (b : Keys Y) {j l : p.Party} {a : Name} (hj : j ∈ C) (hb : b.key j ∈ Y.Γ.keygen.support) (hl : l ∈ X.makers (.attempt a) \ C) (o : Owner p) (m : List (Y.accounting C).Part) :
    ∀ x ∈ (run C' Q key g t (opening l a) (({}, {}, {}), {}) b).support, let s := x.1.2.1
      let y := keyPoints C' (s.1.points a) a (routes g (.inr (.inr a))) j + Pi.single o 1
      ∃ σ, ∀ (Z : Y.Cheats C) (N : Y.Net Z.σ), N.front = s.1 →
        ∀ z ∈ (run C' Q key g t (verdict Z j (.inl (.keys a y)) (m, σ) N) x.1.2 x.2.1).support, z.1.1.1 = some False := by
  intro x hx s y
  obtain ⟨e, fix, -, y₀, -, told⟩ := opening_ends fine.ok hk hl x hx
  have kept := ends_kept fine _ (Sworn.keeps p X C C' Q ε key _ fine).1 x hx
  obtain ⟨k, fix⟩ := Option.ne_none_iff_exists'.1 fix
  obtain ⟨named, -⟩ := (Sworn.truth_of (Sworn.rowsExact_of Sworn.rowKey Sworn.rowWide) p X Y C C' ε key _ (keysIn g) _ l fine ok kept).1 _ told
  obtain ⟨σ, passes⟩ : ∃ σ, Y.Γ.checks (b.key j).1 (Y.code (.summary j (more g (.summary (formed g s.1 j (.inl (.keys a y)) m))))) σ := by_contra fun n =>
    (((PMF.toOuterMeasure_apply_eq_one_iff _ _).2 fun _ _ ⟨σ, _, h⟩ => n ⟨σ, h⟩).ge.trans (signs.2 _ hb _)).not_gt (ENNReal.ofReal_lt_one.2 small)
  refine ⟨σ, fun Z N front z hz => ?_⟩
  let S : Y.Statement := onKeys a y
  let u := handOf Y C' (worldOf key (routes g) (keysIn g) s.1 s.2.2 (sourcesOf (.inl (.keys a y))) k.1) j .key
  have row (i : Owner p) : u (.owner a i) - y i = -Pi.single (M := fun _ => X.R.K) o 1 i := by
    simp [u, y, handOf, World.hand, worldOf, Ledger.named, sourcesOf]
  have flat (c : Ring) : (S c).blocks = [] := by cases c <;> simp [S, onKeys, plain, rows]
  have deep : Checks.depth (G := (Y.accounting C).toChecks) S = 0 := Nat.le_zero.1 (Finset.sup_le fun c _ => by rw [flat]; rfl)
  have all : (S .key).all.map (·.1) = univ.toList.map fun i => (⟨[], fun v => v.1 (.owner a i) - y i⟩ : RobustTools.Quad _ X.R.K) := by
    simp [S, onKeys, plain, rows, RobustTools.Claim.all, comp_def]
  refine (false_row_named (key := key) (Q := Q) fine ok g t x.2.1 Z N s x.1.2.2 (.inl (.keys a y)) (m, σ) hj fix front ⟨named.1, named.2, Nat.zero_le _⟩
    (fun c => .inl (flat c)) (e ▸ passes) ⟨.key, fun h => ?_⟩ (fun ⟨_, _, c, no, zero⟩ => ?_) z hz).1
  · obtain ⟨q, hq, e⟩ := List.mem_map.1 (all ▸ List.mem_map.2 ⟨o, mem_toList.2 (mem_univ o), rfl⟩ : _ ∈ (S .key).all.map (·.1))
    have := h q hq
    rw [e] at this
    have : u (.owner a o) - y o = 0 := (zero_add _).symm.trans this
    simp [row] at this
  · cases c
    case key =>
      have plain : (S .key).Plain := by
        refine List.flatMap_eq_nil_iff.2 fun q hq => ?_
        have := List.mem_map_of_mem (f := Prod.fst) hq
        rw [show (S .key).all.map Prod.fst = _ from all] at this
        obtain ⟨i, -, e⟩ := List.mem_map.1 this
        rw [← e]; rfl
      have ω (n) : Checks.omega (G := (Y.accounting C).toChecks) (formed g s.1 j (.inl (.keys a y)) m).talk .key n = 1 := by
        show Checks.omega (G := (Y.accounting C).toChecks) (heard g m (Checks.depth (G := (Y.accounting C).toChecks) S + 2) _ []) .key n = 1
        rw [deep]
        simp [heard, Checks.omega, ones _ _ _]
      change Checks.delta (G := (Y.accounting C).toChecks) S _ _ _ = 0 at zero
      rw [Checks.delta, if_pos plain, flat] at zero
      simp only [List.length_nil, Checks.folded, RobustTools.Claim.start, neg_neg, ω, one_mul] at zero
      have e := congrArg (fun L => (L.map fun q => q.rest (u, fun _ => 0)).sum) all
      simp only [List.map_map, comp_def, row] at e
      have : ((S .key).all.map fun q => q.1.rest (u, fun _ => 0)).sum = 0 := zero
      rw [e, sum_map_toList, sum_neg_distrib, sum_pi_single', if_pos (mem_univ o)] at this
      exact one_ne_zero (neg_eq_zero.1 this)
    all_goals exact no nofun

end RobustTables.Witness
