import Refine.Glaze.Proof.Pairs.Worlds
/-! # The game around unmask -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
variable {Y : Setup} {α β : Type} {K : KeyTable Y} (a : Common.Rho × Common.Mat) (d : Deal Y.ρ) (B : Adversary Y.S (Forgery (types Y.G)))

def lifted₇ (p : OnPoints Y α) : Prog (Y.Point ⊕ MaskAt) (Split Y) α := p.via fun z => call (R := Split Y) (.inl z)
def hostSplit : (x : Common.Threshold.Move Y.S ⊕ MaskAt) → Config Y.S → Prog (Y.Point ⊕ MaskAt) (Split Y)
    (Two Common.Threshold.Move.Reply (fun _ => Response) x × Config Y.S)
  | .inl x, c => lifted₇ (Y.model.answer x c)
  | .inr z, c => (·, c) <$> call (R := Split Y) (.inr z)
def keysOf (K : KeyTable Y) (l : Party Y.ρ) : Party Y.ρ → B32 := ((inputOf (S := Y.S) Y.C (dealtAt a d K)).2 l).elim 0 (·.1.1.1.2.2.pair)
def splitGame (K : KeyTable Y) : Prog (Y.Point ⊕ MaskAt) (Split Y) Prop :=
  (Prod.fst <$> (B (inputOf (S := Y.S) Y.C (dealtAt a d K))).serve (mending (keysOf a d K)) (fun _ _ => ∅, fun _ _ _ => 0)).serve hostSplit (opens₇ a d K) >>=
    fun r => lifted₇ (Y.model.unapproved 0 r.1 r.2)
theorem unmask_game : realGame K a d (unmask B) = Common.aside (maskLaw Y) (splitGame a d B K) := by
  let ν := maskLaw Y
  have up {γ : Type} (p : OnPoints Y γ) (T) : (lifted₇ p).serve (Common.keeps ν) T = (·, T) <$> p := by
    induction p with
    | ret a => rfl
    | draw q c ih => exact congrArg (Prog.draw q) (funext ih)
    | ask z c ih => exact congrArg (Prog.ask z) (funext ih)
  have run {γ : Type} (p : Mending Y γ) : ∀ c T, (p.serve hostSplit c).serve (Common.keeps ν) T =
      (fun r => ((r.1.1, r.2), r.1.2)) <$> (p.serve (Common.keeps ν) T).serve Y.model.answer c := by
    induction p with
    | ret a => exact fun _ _ => rfl
    | draw q k ih => exact fun c T => congrArg (Prog.draw q) (funext fun x => ih x c T)
    | ask y k ih =>
      intro c T
      have : (hostSplit y c).serve (Common.keeps ν) T = (fun r => ((r.1.1, r.2), r.1.2)) <$> (Common.keeps ν y T).serve Y.model.answer c := by
        rcases y with y | y
        · rw [hostSplit, up, Common.keeps, Common.serve_map, Common.serve_call, Functor.map_map]
        · rw [hostSplit, Common.serve_map, Common.serve_call]
          unfold Common.keeps
          dsimp only
          cases T y <;> rfl
      rw [show (Prog.ask y k).serve hostSplit c = hostSplit y c >>= fun r => (k r.1).serve hostSplit r.2 from rfl,
        show (Prog.ask y k).serve (Common.keeps ν) T = Common.keeps ν y T >>= fun r => (k r.1).serve (Common.keeps ν) r.2 from rfl,
        Common.serve_seq, Common.serve_seq, this, bind_map_left, map_bind]
      exact congrArg _ (funext fun r => ih _ _ _)
  unfold realGame unmask Common.aside
  rw [splitGame, Common.serve_seq, run, bind_map_left, map_bind, Common.serve_map, bind_map_left]
  refine congrArg _ (funext fun r => ?_)
  rw [up, Functor.map_map]
  exact (id_map _).symm
def ownOf (gg : (c : Y.Point ⊕ MaskAt) → Split Y c) (x : MaskAt) : Response := gg (.inr x)
/-- What unmask adds to a response. -/
def mendAt (gg : (c : Y.Point ⊕ MaskAt) → Split Y c) (key : Party Y.ρ → Party Y.ρ → B32) (t : Marks Y) (i : Party Y.ρ) :
    Command (types Y.G) ⊕ In₂ Y.G → Response
  | .inr (.answer id b _) => signed (Γ := Y.G) (t.1 i id) i fun l => if l ∈ ((t.1 i id).erase i).filter (· ∈ Y.C) then
      ownOf gg (key l i, t.2 i id b) - maskIn (fun z => gg (.inl z)) (key l i, t.2 i id b) else 0
  | _ => 0
theorem fixed_each {Z : Type} {V : Z → Type} (g : (z : Z) → V z) : ∀ {n} {f : Fin n → Prog Z V α} (v : Fin n → α),
    (∀ j, fixed g (f j) = .pure (v j)) → fixed g (Common.each n f) = .pure v
  | 0, _, _, _ => congrArg PMF.pure (Subsingleton.elim _ _)
  | _ + 1, _, v, h => by
    rw [Common.each_succ, fix_bind, h 0, PMF.pure_bind, fix_bind, fixed_each g (fun j => v j.succ) fun j => h j.succ, PMF.pure_bind]
    exact congrArg PMF.pure (Fin.cons_self_tail v)
theorem serve_each {Q Q' σ : Type} {A : Q → Type} {A' : Q' → Type} (h : (x : Q) → σ → Prog Q' A' (A x × σ)) (s : σ) :
    ∀ {n} (f : Fin n → Prog Q A α) (f' : Fin n → Prog Q' A' α), (∀ j, (f j).serve h s = (·, s) <$> f' j) →
      (Common.each n f).serve h s = (·, s) <$> Common.each n f'
  | 0, _, _, _ => rfl
  | n + 1, f, f', e => by
    rw [Common.each_succ, Common.each_succ, Common.serve_seq, e 0, bind_map_left, map_bind]
    refine congrArg _ (funext fun x => ?_)
    rw [Common.serve_seq, serve_each h s _ _ fun j => e j.succ, bind_map_left, map_bind]; rfl
/-- The game around unmask is the named game on two tables. -/
theorem split_parted (hN : Y.ρ.N ≤ 20) (gg : (c : Y.Point ⊕ MaskAt) → Split Y c) :
    fixed gg (splitGame a d B K) = fixed gg ((namedGame K a d B).via (twoTables K).run) := by
  have up {γ : Type} (p : OnPoints Y γ) : fixed gg (lifted₇ p) = fixed (fun z => gg (.inl z)) p := fixed_through (fun _ => rfl) p
  have plain {z : Y.Point} (h : atMask z = false) : aparted z = ⟨.inl z, fun v => v⟩ := by unfold aparted; split <;> first | rfl | cases h
  have e (z) (h : atMask z = false ∨ Hon z) : (tagged K z).2 ((twoTables K (tagged K z).1).2 (gg (twoTables K (tagged K z).1).1)) =
      (rekey (keyOfName K) z).2 (gg (.inl (rekey (keyOfName K) z).1)) := by
    by_cases c : Hon z
    · rw [tagged_hon K c]; rfl
    · rw [tagged_not K c]
      show (rekey _ z).2 ((aparted _).2 (gg (aparted _).1)) = _
      rw [plain ((rekey_mask _ z).trans (h.resolve_right c))]
  rw [fixed_named, fixed_namedGame, ← whole_run (g' := fun z => gg (.inl z)) (corr := mendAt gg (keysOf a d K)) _ hN
    (fun i _ => twin_of hN (fun z h => e z (.inl h)) i) (fun _ => by rw [e _ (.inl rfl)]; rfl) (fun t i hi l x m => ?_) _ _ _ _ (paired_start a d),
    splitGame, fix_bind, Common.serve_map, Common.serve_serve_pair, fix_map, fix_map, Common.fixed_serve, PMF.bind_map, PMF.bind_map]
  · refine congrArg₂ PMF.bind ?_ (funext fun r => up _)
    · congr 1
      funext x ⟨t, c⟩
      have other (x : Common.Threshold.Move Y.S) : fixed gg ((fun r => (r.1.1, r.1.2, r.2)) <$> ((·, t) <$> passOn x).serve hostSplit c) =
          (fixed (fun z => gg (.inl z)) (Y.model.answer x c)).map fun r => (r.1, t, r.2) := by
        rw [Common.serve_map, passOn, Common.serve_call, Functor.map_map, fix_map, hostSplit, up]
      rcases x with z | ⟨i, run, x | ⟨x, os⟩⟩ | _ | _
      · rcases key_cases z with h | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;> try rfl
        rcases z with (_ | (z | _) | _) | _ <;> try rfl
        cases z <;> rfl
      · exact (other _).trans (by simp only [mended, Sum.map_inl, mendAt, shifted_zero, Option.map_id', Marks.after, Sum.elim_inl]; congr; funext r; cases r.1 <;> rfl)
      · rw [mending, Common.serve_seq, map_bind, fix_bind, passOn, Common.serve_call, hostSplit, up]
        refine congrArg _ (funext fun r => ?_)
        by_cases an : ∃ id b y, x = .answer id b y
        swap
        · cases x <;> first | rfl | exact (an ⟨_, _, _, rfl⟩).elim
        obtain ⟨id, b, y, rfl⟩ := an
        dsimp only
        rw [Common.serve_seq, Common.serve_map, forMembers, serve_each hostSplit r.2 _ (fun l => if l ∈ ((t.1 i id).erase i).filter (· ∈ Y.C) then do
          pure ((show Response from ← call (R := Split Y) (.inr (keysOf a d K l i, t.2 i id b))) -
            (show Response from ← call (R := Split Y) (.inl (maskPoint (keysOf a d K l i, t.2 i id b))))) else pure 0) fun l => by split <;> rfl,
          map_bind, fix_bind, fix_map, fix_map, fixed_each gg (fun l => if l ∈ ((t.1 i id).erase i).filter (· ∈ Y.C) then
            ownOf gg (keysOf a d K l i, t.2 i id b) - maskIn (fun z => gg (.inl z)) (keysOf a d K l i, t.2 i id b) else 0)
          fun l => by split <;> rfl, PMF.pure_map, PMF.pure_map, PMF.pure_bind]
        rfl
      all_goals exact other _
  by_cases an : ∃ id b y, x = .inr (.answer id b y)
  swap
  · refine .inl ?_
    rcases x with _ | x
    · exact add_zero _
    · cases x <;> first | exact add_zero _ | exact (an ⟨_, _, _, rfl⟩).elim
  obtain ⟨id, b, y, rfl⟩ := an
  rcases pr : provedAt l id b with _ | v
  · exact .inr ⟨_, _, _, rfl, pr⟩
  have : t.1 i id = v.1 ∧ t.2 i id b = v.2 := by
    obtain ⟨q, hq, pr⟩ := Option.bind_eq_some_iff.1 pr
    split at pr <;> cases pr
    exact ⟨(m id q hq).1, (m id q hq).2 _ _ _ _ _ ‹_›⟩
  refine .inl ?_
  simp only [gap, mendAt, pr, Option.elim_some, this.1, this.2, signed, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j hj => ?_
  have zero : maskIn (fun z => gg (.inl z)) (K (min i j) (max i j), v.2) - maskIn (fun z => (tagged K z).2 ((twoTables K (tagged K z).1).2
      (gg (twoTables K (tagged K z).1).1))) (nameOf (min i j, max i j), v.2) + (if j ∈ (v.1.erase i).filter (· ∈ Y.C) then
      ownOf gg (keysOf a d K j i, v.2) - maskIn (fun z => gg (.inl z)) (keysOf a d K j i, v.2) else 0) = 0 := by
    by_cases c : j ∈ Y.C
    · have n : ¬ Hon (maskPoint (Y := Y) (nameOf (min i j, max i j), v.2)) := by
        rintro ⟨_, ⟨⟩, x, hx, y, hy, w⟩
        cases nameOf_inj hN w
        rcases le_total i j with o | o
        exacts [hy (by rwa [max_eq_right o]), hx (by rwa [min_eq_right o])]
      have k : keysOf a d K j i = K (min i j) (max i j) := by simp only [keysOf, inputOf, if_pos c, Option.elim_some, dealtAt, dealt, min_comm j, max_comm j]
      rw [if_pos (Finset.mem_filter.2 ⟨hj, c⟩), k, maskIn, maskIn, tagged_not K n, ← key_name (K := K) hN (min i j, max i j)]
      exact sub_add_sub_cancel' .. |>.trans (sub_self _)
    · have h : Hon (maskPoint (Y := Y) (nameOf (min i j, max i j), v.2)) := ⟨_, rfl, _, by rcases le_total i j with o | o <;> simpa [o], _,
        by rcases le_total i j with o | o <;> simpa [o], rfl⟩
      rw [if_neg fun w => c (Finset.mem_filter.1 w).2, add_zero, maskIn, maskIn, e _ (.inr h), ← key_name (K := K) hN (min i j, max i j)]
      exact sub_self _
  split
  · exact zero
  · rw [← neg_add, zero, neg_zero]

end Refine.Glaze.Play
