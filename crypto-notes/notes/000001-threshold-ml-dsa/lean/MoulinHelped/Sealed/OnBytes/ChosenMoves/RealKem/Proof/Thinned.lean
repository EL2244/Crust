import MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem.Proof.Plan
import MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem.Proof.TablesLevels
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.TablesThin
import MoulinHelped.Sealed.OnBytes.Proof.CoreTopSound
/-! # The service over keys and the KEM, as plain calls at level 0, until a decapsulation fails -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof MoulinHelped.Threshold
open scoped ENNReal
variable {G : Setup} {α β : Type} (K : MoulinHelped.Kem)
attribute [local irreducible] pairOf

theorem head_padded (m : Short) : head (pad m) = m := funext fun n => by simp [head, pad]
def padKem : (x : Kem G) → PMF x.Ans | .encaps _ m => .pure (pad m) | .secret .. => unif _
abbrev padLaw (G : Setup) : (z : Oracle G ⊕ Kem G) → PMF (RealAns G z) := laws (Oracle.law G) padKem
theorem names_le (P : Prims G Bool) : avg (unif (Holder G → Dig)) (fun f => lazy (padLaw G) (P.via (plainly f)) (fun _ => none) true) ≤
    lazy (@wideLaw padData G) (P.via (direct 0)) (fun _ => none) true := by
  have inj : Injective (site (G := G)) := by
    rintro ((((a | a) | a) | (⟨_, _⟩ | ⟨_, _⟩)) | a | a) ((((b | b) | b) | (⟨_, _⟩ | ⟨_, _⟩)) | b | b) u <;> cases u <;> rfl
  have r := tools.tables.1 _ _ _ _ _ (laws (padLaw G) fun _ : Holder G => unif Dig) (@wideLaw padData G) site siteAs (P.via byName) inj fun z => by
    rcases z with (((a | a) | a) | (⟨_, _⟩ | ⟨_, _⟩)) | a | a <;> exact PMF.map_id _
  refine le_trans (avg_le_avg fun f _ => le_of_eq ?_) ((lazy_names (padLaw G) (P.via byName)).trans (le_of_eq (congrArg (fun q : PMF Bool => q true) (r.symm.trans ?_))))
  · rw [via_twice]
    refine congrArg (fun h => lazy (padLaw G) (P.via h) (fun _ => none) true) (funext fun x => ?_)
    rcases x with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨_ | _, (_ | _ | _ | _) | ⟨⟨⟩⟩, _⟩ <;> rfl
  · rw [via_twice]
    refine congrArg (fun h => lazy (@wideLaw padData G) (P.via h) fun _ => none) (funext fun x => ?_)
    rcases x with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨_ | _, (_ | _ | _ | _) | ⟨⟨⟩⟩, _⟩ <;> rfl
theorem lazy_sound {Z : Type} {V : Z → Type} [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {p p' : Prog Z V Bool}
    (h : ∀ g, (∀ z, g z ∈ (ν z).support) → fixed g p true ≤ fixed g p' true) : lazy ν p (fun _ => none) true ≤ lazy ν p' (fun _ => none) true := by
  have e (p : Prog Z V Bool) := tools.tables.1 Z Z Bool V V ν ν id (Core.mend ν) p injective_id (Core.mend_law ν)
  rw [← e, ← e p']
  have := lazy_le ν (p.via fun z => Core.mend ν z <$> call z) (p'.via fun z => Core.mend ν z <$> call z) (pure false) 1 0 fun g => by
    rw [Core.fixed_mend, Core.fixed_mend, one_mul, add_zero]; exact (h _ fun z => Core.mend_mem ν z _).trans le_self_add
  rw [lazy_pure, one_mul] at this
  exact this.trans_eq (by simp)

/-! ## At a fixed table -/
variable (x : Party G → Dig) (g : (z : Oracle G ⊕ Kem G) → RealAns G z)
/-- The oracles of g, with the KEM under the seeds x. -/
def keyedTable : (z : Oracle G ⊕ Kem G) → RealAns G z
  | .inl z => g (.inl z) | .inr (.encaps j m) => (encaps K (publicKeys K x j) m).1 | .inr (.secret j c) => decaps K (x j) c
abbrev oracles : (z : Oracle G) → Oracle.Ans G z := fun z => g (.inl z)
def Quiet : Prim G → Prop | .send .. | .encaps .. | .reveal .. => False | _ => True
theorem quiet_locking (k : Keys G) (i j h R u) : Only Quiet (locking k i j h R u) := by
  unfold locking; split_ifs
  · refine Only.bind ?_ fun _ => by rcases u with (_ | _ | _ | _) | ⟨⟨⟩⟩ <;> exact ⟨trivial, fun _ => trivial⟩
    cases h
    exacts [trivial, ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩]
  · exact ⟨trivial, fun _ => trivial⟩
theorem quiet_using (k : Keys G) (i j h R u) : Only Quiet (using' k i j h R u) := quiet_locking ..
theorem quiet_want (k : Keys G) (i) (κ : Ring G) (y : Want G) : Only Quiet (wantPrim i k κ y) := by
  cases y with
  | runKey | tag => exact quiet_using ..
  | check | expects => exact (quiet_using ..).map _
  | due v S y => exact (Only.mapM' (fun j => quiet_using k i j (κ j) κ.new (.mark .view j i v)) _).map _
  | deposit _ v S => exact (Only.mapM' (fun j => (quiet_using k i j (κ j) κ.new (.pad v (pairOf i j))).map _) _).map _
  | padded v S | verdict v S => exact ((Only.mapM' (fun j => (quiet_using k i j (κ j) κ.new (.pad v (pairOf i j))).map _) _).map _).map _
  | close l v S last m =>
    refine (Only.mapM' (fun j => quiet_using k i j (κ j) κ.new (.mark l i j v)) _).bind fun _ =>
      (Only.mapM' (fun j => quiet_using k i j (κ j) κ.new (.mark l j i v)) _).bind fun _ => ?_
    cases last
    · exact ⟨trivial, fun _ => trivial⟩
    · exact (Only.mapM' (fun _ => by exact ⟨trivial, fun _ => trivial⟩) _).bind fun _ => ⟨trivial, fun _ => trivial⟩
  | _ => exact ⟨trivial, fun _ => trivial⟩
variable (f : Holder G → Dig)
theorem opened_quiet {p : Prims G α} (h : Only Quiet p) (b : Bool) :
    fixed g ((p.serve (opening'' K) (x, b)).via (plainly f)) = (fixed (keyedTable K x g) (p.via (plainly f))).map (·, x, b) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, x, b) a).symm
  | draw q k ih => exact (congrArg q.bind (funext fun c => ih c (h c))).trans (PMF.map_bind ..).symm
  | ask z k ih =>
    rcases z with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨_ | _, (_ | _ | _ | _) | ⟨⟨⟩⟩, _⟩
    case send | encaps | reveal => exact h.1.elim
    all_goals exact ih _ (h.2 _)
/-- Once the mark is set, the verdict is true. -/
theorem opened_marked (p : Prims G Bool) : fixed g ((p.serve (opening'' K) (x, true) >>= fun r => pure (r.1 || r.2.2)).via (plainly f)) true = 1 := by
  induction p with
  | ret a => show PMF.pure (a || true) true = 1; simp
  | draw q k ih => exact (bind_true ..).trans ((congrArg (avg q) (funext ih)).trans (avg_const ..))
  | ask z k ih =>
    rcases z with _ | _ | _ | _ | _ | _ | ⟨i, s, t, j⟩ | _ | _ | _ | ⟨_ | _, (_ | _ | _ | _) | ⟨⟨⟩⟩, _⟩
    case send =>
      show fixed g (Prog.via _ ((opening'' K (.send i s t j) (x, true) >>= _) >>= _)) true = 1
      rw [opening'']; by_cases c : j ∈ G.corrupt
      · simp only [if_pos c]; exact ih _
      · simp only [if_neg c]; exact ih _
    all_goals exact ih _
theorem purse_free {i : Party G} {u : Purse G} (e : u.seed = x i) {p : Real G α}
    (h : Only (fun | .inl _ => True | .inr (.secret j c) => j = i ∨ (u.made.lookup (j, c)).getD 0 = decaps K (x j) c | _ => False) p) :
    fixed (oracles g) (p.serve (Purse.use K i) u) = (fixed (keyedTable K x g) p).map (·, u) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, u) a).symm
  | draw q k ih => exact (congrArg q.bind (funext fun c => ih c (h c))).trans (PMF.map_bind ..).symm
  | ask z k ih =>
    rcases z with z | ⟨j, m⟩ | ⟨j, c⟩
    · exact ih _ (h.2 _)
    · exact h.1.elim
    · have : (if j = i then decaps K u.seed c else (u.made.lookup (j, c)).getD 0) = decaps K (x j) c := by
        split_ifs with w
        · rw [e, w]
        · exact h.1.resolve_left w
      show fixed _ ((k (if j = i then decaps K u.seed c else (u.made.lookup (j, c)).getD 0)).serve _ u) = _
      rw [this]; exact ih _ (h.2 _)
/-- Each kept secret is the one that decapsulation gives, and each ciphertext in l has one. -/
def Pursed (l : List (Party G × Party G × Ct)) (u : Party G → Purse G) : Prop :=
  (∀ i, (u i).seed = x i ∧ (u i).pk = publicKeys K x ∧ ∀ y ∈ (u i).made, y.2 = decaps K (x y.1.1) y.1.2) ∧ ∀ y ∈ l, y.2.1 ∉ G.corrupt → ∃ k, (y.2, k) ∈ (u y.1).made
theorem lookup_kept {A B : Type} [BEq A] [LawfulBEq A] {l : List (A × B)} {a : A} {b d v : B} (m : (a, b) ∈ l) (h : ∀ c, (a, c) ∈ l → c = v) : (l.lookup a).getD d = v := by
  induction l with
  | nil => cases m
  | cons y l ih =>
    obtain ⟨a', c⟩ := y
    by_cases e : a = a'
    · subst e; rw [List.lookup_cons_self]; exact h c (.head _)
    · rw [List.lookup_cons, beq_false_of_ne e]
      exact ih ((List.mem_cons.1 m).resolve_left fun w => e (congrArg Prod.fst w)) fun c w => h c (.tail _ w)
def isKem : Svc G → Bool := (· matches .kem ..)
variable {K x} (k : Keys G)
theorem thin_step (sd : ∀ j m, g (.inr (.encaps j m)) = pad m) (z : Svc G) {l u} (kn) (nb : ¬ z.bad) (nk : ¬ isKem z) (m : Mine z l) (A : Pursed K x l u) :
    ∃ (q : PMF z.Ans) (a : z.Ans → Party G → Purse G) (b : z.Ans → Bool), fixed (oracles g) (withPurses K z (mix k f, u)) = q.map (fun y => (y, mix k f, a y)) ∧
    fixed g (((thinning z (k, kn)).serve (opening'' K) (x, false)).via (plainly f)) = q.map (fun y => ((y, k, kn), x, b y)) ∧
    ∀ y ∈ q.support, b y = false → Pursed K x (grow z y ++ l) (a y) := by
  have plain (y : z.Ans) (e : fixed (oracles g) (withPurses K z (mix k f, u)) = .pure (y, mix k f, u))
      (e' : fixed g (((thinning z (k, kn)).serve (opening'' K) (x, false)).via (plainly f)) = .pure ((y, k, kn), x, false)) (w : ∀ y, grow z y = []) :
      ∃ (q : PMF z.Ans) (a : z.Ans → Party G → Purse G) (b : z.Ans → Bool), fixed (oracles g) (withPurses K z (mix k f, u)) = q.map (fun y => (y, mix k f, a y)) ∧
      fixed g (((thinning z (k, kn)).serve (opening'' K) (x, false)).via (plainly f)) = q.map (fun y => ((y, k, kn), x, b y)) ∧
      ∀ y ∈ q.support, b y = false → Pursed K x (grow z y ++ l) (a y) :=
    ⟨.pure y, fun _ => u, fun _ => false, by rw [e, PMF.pure_map], by rw [e', PMF.pure_map], fun y _ _ => by rw [w y]; exact A⟩
  cases z with
  | ora | side | ask | more => exact plain _ rfl rfl fun _ => rfl
  | key p =>
    refine plain _ rfl ?_ fun _ => rfl
    by_cases h : Shut p
    · simp only [thinning, if_pos h]; rfl
    · simp only [thinning, if_neg h, show (mix k f).1 p = k.1 p from if_neg h]; rfl
  | hedge i =>
    refine plain _ rfl ?_ fun _ => rfl
    by_cases h : i ∈ G.corrupt
    · simp only [thinning, if_pos h, show (mix k f).2 i = k.2 i from if_pos h]; rfl
    · simp only [thinning, if_neg h]; rfl
  | kem c y => exact (nk rfl).elim
  | wish i y =>
    have hi : i ∉ G.corrupt := by simpa [Svc.bad] using nb
    have key (j) (h : Option (Handle G)) (w : ∀ h' ∈ h, j ∈ G.corrupt ∨ (i, j, h'.from i j) ∈ l) : Only (fun
        | .inl _ => True | .inr (.secret j c) => j = i ∨ ((u i).made.lookup (j, c)).getD 0 = decaps K (x j) c | _ => False)
        (keyOf i (fun j => (mix k f).1 (pairOf i j)) j h) := by
      rcases h with _ | h
      · trivial
      · rw [keyOf]; split_ifs with c
        · exact ⟨trivial, fun _ => ⟨.inl rfl, fun _ => ⟨trivial, fun _ => trivial⟩⟩⟩
        obtain ⟨s, ms⟩ := A.2 _ ((w h rfl).resolve_left c) c
        exact ⟨.inr (lookup_kept ms fun c mc => (A.1 i).2.2 _ mc), fun _ => ⟨trivial, fun _ => ⟨.inl rfl, fun _ => ⟨trivial, fun _ => trivial⟩⟩⟩⟩
    have quiet (ns : ∀ s t j, y ≠ .send s t j) (qp : Only Quiet (y.prim i k)) (w : ∀ r, grow (.wish i y) r = []) (free : Only (fun
        | .inl _ => True | .inr (.secret j c) => j = i ∨ ((u i).made.lookup (j, c)).getD 0 = decaps K (x j) c | _ => False)
        (y.real i (fun j => (mix k f).1 (pairOf i j)) ((mix k f).2 i))) :
        ∃ (q : PMF y.Ans) (a : y.Ans → Party G → Purse G) (b : y.Ans → Bool), fixed (oracles g) (withPurses K (.wish i y) (mix k f, u)) = q.map (fun y => (y, mix k f, a y)) ∧
        fixed g (((thinning (.wish i y) (k, kn)).serve (opening'' K) (x, false)).via (plainly f)) = q.map (fun y => ((y, k, kn), x, b y)) ∧
        ∀ r ∈ q.support, b r = false → Pursed K x (grow (.wish i y) r ++ l) (a r) := by
      refine ⟨fixed (keyedTable K x g) (y.real i (fun j => (mix k f).1 (pairOf i j)) ((mix k f).2 i)), fun _ => u, fun _ => false, ?_, ?_, fun r _ _ => by rw [w r]; exact A⟩
      · rw [withPurses, fixed_map, purse_free K x g (A.1 i).1 free, PMF.map_comp]
        exact congrArg (PMF.map · _) (funext fun r => congrArg (fun v => (r, mix k f, v)) (update_eq_self ..))
      · rw [thinning, serve_map', Hop.via_map, fixed_map, opened_quiet K x g f qp, fixed_wish _ k f hi _ ns, PMF.map_comp]; rfl
    cases y with
    | old κ y => exact quiet nofun (quiet_want ..) (fun _ => rfl) ((only_mapM _ fun j w => (key j _ (m j w)).map _).bind fun _ => only_lift (fun _ => trivial) i κ _)
    | cts | context | cohort => exact quiet nofun ⟨trivial, fun _ => trivial⟩ (fun _ => rfl) ⟨trivial, fun _ => trivial⟩
    | wide s th =>
      exact quiet nofun ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩⟩ (fun _ => rfl)
        ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩⟩⟩⟩
    | flow j h rid out =>
      exact quiet nofun ((quiet_using ..).bind fun _ => ⟨trivial, fun _ => (quiet_locking ..).bind fun _ => trivial⟩) (fun _ => rfl)
        ((key j h m).bind fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩⟩)
    | send s t j =>
      let c : Short := g (.inl (.inr (.coins (g (.inl (.inl (.inr (.secret (g (.inl (.inl (.inr (.draw (f (.inr i)) s))))) i (s.1 % 2 ^ 64)))))) t i j)))
      let y := encaps K (publicKeys K x j) c
      by_cases cj : j ∈ G.corrupt
      · refine ⟨.pure (pad c), fun _ => u, fun _ => false, ?_, ?_, fun r _ _ => ⟨A.1, fun a ma n => ?_⟩⟩
        · rw [PMF.pure_map, withPurses, show (mix k f).2 i = f (.inr i) from if_neg hi, Wish.real]
          simp only [if_pos cj]
          show PMF.pure (pad c, mix k f, update u i (u i)) = _
          rw [update_eq_self]
        · rw [PMF.pure_map, thinning, Wish.prim, serve_map', Hop.via_map, fixed_map]
          show PMF.map _ (fixed g (Prog.via _ (opening'' K (.send i s t j) (x, false) >>= _))) = _
          rw [opening'']; simp only [if_pos cj]
          show PMF.map _ (PMF.pure (pad (head (g (.inr (.encaps j c)))), x, false)) = _
          rw [sd, head_padded, PMF.pure_map]
        · exact (List.mem_cons.1 ma).elim (fun e => (n (e ▸ cj)).elim) fun ma => A.2 a ma n
      refine ⟨.pure y.1, fun _ => update u i { u i with made := (u i).made ++ [((j, y.1), y.2)] }, fun _ => decide (decaps K (x j) y.1 ≠ y.2), ?_, ?_, ?_⟩
      · rw [PMF.pure_map, withPurses, show (mix k f).2 i = f (.inr i) from if_neg hi, Wish.real]
        simp only [if_neg cj]
        show PMF.pure ((encaps K ((u i).pk j) c).1, mix k f, update u i { u i with made := (u i).made ++ [((j, (encaps K ((u i).pk j) c).1), (encaps K ((u i).pk j) c).2)] }) = _
        simp only [(A.1 i).2.1, y]
      · rw [PMF.pure_map, thinning, Wish.prim, serve_map', Hop.via_map, fixed_map]
        show PMF.map _ (fixed g (Prog.via _ (opening'' K (.send i s t j) (x, false) >>= _))) = _
        rw [opening'']; simp only [if_neg cj]
        show PMF.map _ (PMF.pure ((encaps K (publicKeys K x j) (head (g (.inr (.encaps j c))))).1, x,
          false || decide (decaps K (x j) (encaps K (publicKeys K x j) (head (g (.inr (.encaps j c))))).1 ≠ (encaps K (publicKeys K x j) (head (g (.inr (.encaps j c))))).2))) = _
        rw [sd, head_padded, Bool.false_or, PMF.pure_map]
      · intro r mr ok
        cases (PMF.mem_support_pure_iff ..).1 mr
        replace ok : decaps K (x j) y.1 = y.2 := by simpa using ok
        clear plain quiet key
        beta_reduce
        refine ⟨fun a => ?_, fun a ma na => ?_⟩
        · by_cases e : a = i
          · subst e; rw [update_self]
            exact ⟨(A.1 a).1, (A.1 a).2.1, fun w mw => (List.mem_append.1 mw).elim ((A.1 a).2.2 w) fun mw => by rw [List.mem_singleton.1 mw]; exact ok.symm⟩
          · rw [update_of_ne e]; exact A.1 a
        · rcases List.mem_cons.1 ma with rfl | ma
          · exact ⟨y.2, by rw [update_self]; exact List.mem_append_right _ (.head _)⟩
          · obtain ⟨s, ms⟩ := A.2 a ma na
            by_cases e : a.1 = i
            · exact ⟨s, by rw [e, update_self]; exact List.mem_append_left _ (e ▸ ms)⟩
            · exact ⟨s, by rw [update_of_ne e]; exact ms⟩
theorem thin_fixed (sd : ∀ j m, g (.inr (.encaps j m)) = pad m) (kn) (p : Served G Bool) : ∀ l u, Law.Calls Svc.bad p 0 → Law.Calls isKem p 0 → Owned p l → Pursed K x l u →
    fixed (oracles g) (p.serve (withPurses K) (mix k f, u) >>= fun r => pure (r.1 || decide (Doubled r.2.2))) true ≤
      fixed g (((p.serve thinning (k, kn) >>= fun r => pure r.1).serve (opening'' K) (x, false) >>= fun r => pure (r.1 || r.2.2)).via (plainly f)) true := by
  induction p with
  | ret a =>
    refine fun _ u _ _ _ A => le_of_eq (congrArg (fun b => PMF.pure (a || b) true) (decide_eq_false fun ⟨i, _, y, my, y', my', e, n⟩ => n ?_))
    rw [(A.1 i).2.2 y my, (A.1 i).2.2 y' my', e]
  | draw q k ih =>
    intro l u c n o A
    exact (bind_true ..).trans_le ((avg_le_avg fun b hb => ih b l u (c b hb) (n b hb) (o b hb) A).trans (bind_true ..).ge)
  | ask z w ih =>
    intro l u c n o A
    obtain ⟨q, a, b, e, e', A'⟩ := thin_step g f k sd z kn (by simpa using c.1) (by simpa using n.1) o.ask.1 A
    show fixed _ ((withPurses K z _ >>= _) >>= _) true ≤ fixed g (Prog.via _ (Prog.serve _ ((thinning z _ >>= _) >>= _) _ >>= _)) true
    rw [LawfulMonad.bind_assoc, LawfulMonad.bind_assoc, Sessions.serve_bind', LawfulMonad.bind_assoc, Hop.via_bind, fixed_bind, fixed_bind, e, e',
      bind_true, bind_true, avg_map, avg_map]
    refine avg_le_avg fun y my => ?_
    cases d : b y
    · simp only [comp, d]; exact ih y _ _ (by simpa using c.2 y) (by simpa using n.2 y) (o.ask.2 y) (A' y my d)
    · simp only [comp, d]; exact (PMF.coe_le_one _ _).trans_eq (opened_marked K x g f _).symm
theorem opener_run (C : View G → Prims G Bool) : (opener K G).run C () =
    .draw (unif (Party G → Dig)) fun x => (C (view K x)).serve (opening'' K) (x, false) >>= fun r => pure (r.1 || r.2.2) := by
  refine Eq.trans ?_ (aside_alone (opener K G).ν (Hop.play (.draw (unif (Party G → Dig)) fun x => .ret (view K x, x, false)) (opening'' K) (fun b s => pure (b || s.2)) C))
  rw [alone, via_play]; rfl
theorem thinned_holds : Thinned := fun G K B nb o nk => by
  have : ∀ z, Countable (RealAns G z) := fun z => by
    rcases z with z | z
    · exact countable_oracle z
    · cases z <;> infer_instance
  rw [keyed, chance_on, @primed_eq G padData]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ((lazy_drawn ..).trans_le ((avg_mix _).trans_le (le_trans (avg_le_avg fun f _ => ?_) (names_le _))))
  refine (lazy_drawn ..).ge.trans ?_
  rw [← tools.tables.1 _ _ _ _ _ (Oracle.law G) (padLaw G) Sum.inl (fun _ y => y) _ Sum.inl_injective fun _ => PMF.map_id _]
  refine lazy_sound _ fun g sd => ?_
  have lift {β} (p : Prog (Oracle G) (Oracle.Ans G) β) : fixed g (p.via fun z => (fun y => y) <$> call (R := RealAns G) (Sum.inl z)) = fixed (oracles g) p := by
    induction p with
    | ret a => rfl
    | draw q k ih => exact congrArg q.bind (funext ih)
    | ask x k ih => exact ih _
  rw [lift, opener_run]
  refine (bind_true ..).trans_le (le_trans ?_ (bind_true ..).ge)
  refine le_of_eq_of_le ((congrArg (avg _) (funext fun k => bind_true ..)).trans (Sessions.avg_swap ..)) (avg_le_avg fun x _ => ?_)
  have e : RealKem.thinned B (view K x) = _ := thin_run fun _ => B (view K x)
  beta_reduce
  rw [e]
  refine le_of_le_of_eq (avg_le_avg fun k _ => ?_) (bind_true ..).symm
  exact thin_fixed g f k (fun j m => (PMF.mem_support_pure_iff ..).1 (sd (.inr (.encaps j m)))) [] (B (view K x)) [] _ (nb _) (nk _) (o _)
    ⟨fun _ => ⟨rfl, rfl, nofun⟩, nofun⟩
end MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem
