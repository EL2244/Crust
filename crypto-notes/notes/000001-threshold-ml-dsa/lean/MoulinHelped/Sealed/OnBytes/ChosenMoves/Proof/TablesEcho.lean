import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.TablesBase
import MoulinHelped.Sealed.OnBytes.Proof.TablesEcho
/-! # A tag of an honest party passes only if it was made -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {α β : Type}
attribute [local irreducible] pairOf
set_option exponentiation.threshold 600

def lowly : (x : Prim G) → Low G x.Ans
  | .ora z | .side z => .ask (.inr z) .ret
  | .ask x => look (.base x)
  | .more x => peek (.base x)
  | .nonce i s => look (.nonce i s)
  | .seeds i s th => look (.seeds i s th)
  | .send i s t j => peek (.sent i s t j)
  | .encaps j m => peek (.made j m)
  | .reveal j c => peek (.secret j c)
  | .half a b h => peek (.half a b h)
  | .eval h u R => extraAs h R u <$> peek (extraOf h R u)
theorem thin_play (B) : (thin G).run B () = Hop.play ((fun K => ((), K, [])) <$> sample (unif (Keys G))) thinning (fun b _ => pure b) B := by
  rw [← aside_alone (thin G).ν (Hop.play ..), alone, via_play]; rfl
theorem tell_run (B) : (learner G).run B () = Hop.play (pure ((), [])) learning (fun b _ => pure b) B := by
  rw [← aside_alone (learner G).ν (Hop.play ..), alone, via_play]; rfl
def told' (x : Prim G) (l : Learnt G) : Low G (x.Ans × Learnt G) := (learning x l).via lowly
theorem via_told (p : Prims G α) (l) : (p.serve learning l).via lowly = p.serve told' l := by
  induction p generalizing l with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b l)
  | ask x k ih => exact (Hop.via_bind ..).trans (congrArg _ (funext fun y => ih y.1 y.2))
def Plain : Prim G → Prop | .reveal .. => False | .more (.half _ _ b _) => b ∈ G.corrupt | _ => True
theorem serve_told {p : Prims G α} (h : Only Plain p) (l) : p.serve told' l = (·, l) <$> p.via lowly := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b (h b))
  | ask x k ih =>
    have e : told' x l = (·, l) <$> lowly x := by
      rcases x with _ | _ | _ | x | _ | _ | _ | _ | _ | _ | _
      any_goals rfl
      · cases x with
        | half => rw [told', learning, if_neg fun w => w.1 h.1]; rfl
        | _ => rfl
      · exact h.1.elim
    show told' x l >>= _ = _ <$> (lowly x >>= _)
    rw [e, bind_map_left, _root_.map_bind]; exact congrArg _ (funext fun y => ih y (h.2 y))
theorem plain_locking (K : Keys G) (i j h R u) : Only Plain (locking K i j h R u) := by
  unfold locking; split_ifs with c
  · refine Only.bind ?_ fun _ => by rcases u with (_ | _ | _ | _) | ⟨⟨⟩⟩ <;> exact ⟨trivial, fun _ => trivial⟩
    cases h
    exacts [trivial, ⟨c, fun _ => ⟨trivial, fun _ => trivial⟩⟩]
  · exact ⟨trivial, fun _ => trivial⟩
theorem plain_using (K : Keys G) (i j h R u) : Only Plain (using' K i j h R u) := plain_locking ..
theorem plain_prim (K : Keys G) (i) (x : Wish G) : Only Plain (x.prim i K) := by
  rcases x with ⟨κ, x⟩ | _ | _ | _ | _ | _ | _
  · cases x with
    | runKey | tag => exact plain_using ..
    | check | expects => exact (plain_using ..).map _
    | due v S y => exact (Only.mapM' (fun j => plain_using K i j (κ j) κ.new (.mark .view j i v)) _).map _
    | deposit _ v => exact (Only.mapM' (fun j => (plain_using K i j (κ j) κ.new (.pad v (pairOf i j))).map _) _).map _
    | padded v | verdict v => exact ((Only.mapM' (fun j => (plain_using K i j (κ j) κ.new (.pad v (pairOf i j))).map _) _).map _).map _
    | close l v S last m =>
      refine (Only.mapM' (fun j => plain_using K i j (κ j) κ.new (.mark l i j v)) _).bind fun _ =>
        (Only.mapM' (fun j => plain_using K i j (κ j) κ.new (.mark l j i v)) _).bind fun _ => ?_
      cases last
      · exact ⟨trivial, fun _ => trivial⟩
      · exact (Only.mapM' (fun _ => by exact ⟨trivial, fun _ => trivial⟩) _).bind fun _ => ⟨trivial, fun _ => trivial⟩
    | _ => exact ⟨trivial, fun _ => trivial⟩
  · exact ⟨trivial, fun _ => trivial⟩
  · exact ⟨trivial, fun _ => trivial⟩
  · exact (plain_using ..).bind fun _ => ⟨trivial, fun _ => (plain_locking ..).bind fun _ => trivial⟩
  · exact ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩⟩
  all_goals exact ⟨trivial, fun _ => trivial⟩
variable (s : Mid G)
theorem low_out (i) (κ : Ring G) (l j v) : (locking s.keys i j (κ j) κ.new (.inl (.mark l i j v))).via lowly = s.mark i κ l j true v := by
  unfold locking Mid.mark; dsimp only; split_ifs <;> first | contradiction | (cases κ j <;> rfl)
theorem low_in (i) (κ : Ring G) (l j v) : (locking s.keys i j (κ j) κ.new (.inl (.mark l j i v))).via lowly = s.mark i κ l j false v := by
  unfold locking Mid.mark; dsimp only; split_ifs <;> first | contradiction | (cases κ j <;> rfl)
theorem low_tag (i) (κ : Ring G) (j v e) : (locking s.keys i j (κ j) κ.new (.inl (.echo i j v e))).via lowly = s.echo i κ j true v e := by
  unfold locking Mid.echo; dsimp only; split_ifs <;> first | contradiction | (cases κ j <;> rfl)
theorem low_test (i) (κ : Ring G) (j v e) : (locking s.keys i j (κ j) κ.new (.inl (.echo j i v e))).via lowly = s.echo i κ j false v e := by
  unfold locking Mid.echo; dsimp only; split_ifs <;> first | contradiction | (cases κ j <;> rfl)
theorem low_run (i j h rid R) : (locking s.keys i j h R (.inl (.run rid (pairOf i j)))).via lowly = s.runKey i j h rid R := by
  unfold locking Mid.runKey; dsimp only; split_ifs <;> first | contradiction | (cases h <;> rfl)
theorem low_late (i j h rid x R) : (locking s.keys i j h R (.inl (.pad rid x))).via lowly = s.pad i j h rid x R := by
  unfold locking Mid.pad; dsimp only; split_ifs <;> first | contradiction | (cases h <;> rfl)
/-- The pad under the name of its key. -/
def Mid.strip (i : Party G) (κ : Ring G) (v : Dig) (j : Party G) : Low G Lane :=
  s.pad i j (κ j) v (pairOf i j) κ.new
theorem lane_plain (rid i κ v) : s.lane false false rid i κ v = s.strip i κ v := funext fun j => by unfold Mid.lane Mid.strip Mid.pad; simp
theorem low_pad (i : Party G) (κ : Ring G) (v S) : (padOf i S fun j => using' s.keys i j (κ j) κ.new (.pad v (pairOf i j))).via lowly = padOf i S (s.strip i κ v) :=
  (via_padOf ..).trans (congrArg (padOf i S) (funext fun j => low_late s ..))
theorem ask_base (x : Spot G) : s.ask false x = look (.base x) := by
  cases x with
  | cover l y v i => simp only [Mid.ask]; split <;> simp
  | markHash v j i y => simp only [Mid.ask]; split <;> simp
  | _ => rfl
def NoEcho : (Cell G ⊕ Extra G) ⊕ Ora → Prop | .inl (.inr (.echo ..)) => False | _ => True
theorem only_key (i j h) : Only NoEcho (s.key i j h) := by
  cases h
  exacts [trivial, ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩]
theorem only_mark (i κ l j o v) : Only NoEcho (s.mark i κ l j o v) := by
  unfold Mid.mark; dsimp only; by_cases c : j ∈ G.corrupt
  · rw [if_pos c]; exact (only_key ..).bind fun _ => ⟨trivial, fun _ => trivial⟩
  · rw [if_neg c]; exact ⟨trivial, fun _ => trivial⟩
theorem only_run (i j h rid R) : Only NoEcho (s.runKey i j h rid R) := by
  unfold Mid.runKey; dsimp only; split_ifs
  exacts [(only_key ..).bind fun _ => ⟨trivial, fun _ => trivial⟩, ⟨trivial, fun _ => trivial⟩]
theorem only_late (i j h rid x R) : Only NoEcho (s.pad i j h rid x R) := by
  unfold Mid.pad; dsimp only; split_ifs
  exacts [(only_key ..).bind fun _ => ⟨trivial, fun _ => trivial⟩, ⟨trivial, fun _ => trivial⟩]
theorem only_pad (i : Party G) (κ : Ring G) (v S) : Only NoEcho (padOf i S (s.strip i κ v)) :=
  (Only.mapM' (fun _ => Only.map _ (only_late s ..)) _).map _
abbrev Tagging (G : Setup) := Option (Handle G) × Party G × Party G × Dig × Tagged
def echoAt (x : Tagging G) (n : Labels G) : (Cell G ⊕ Extra G) ⊕ Ora := .inl (.inr (.echo x.1 x.2.1 x.2.2.1 n x.2.2.2.1 x.2.2.2.2))
theorem only_echo (i) (κ : Ring G) (j) (o : Bool) (v e) :
    Only (fun z => NoEcho z ∨ ∃ n, z = echoAt (κ j, (if o then (i, j) else (j, i)).1, (if o then (i, j) else (j, i)).2, v, e) n) (s.echo i κ j o v e) := by
  unfold Mid.echo; dsimp only; by_cases c : j ∈ G.corrupt
  · rw [if_pos c]; cases κ j
    exacts [⟨.inl trivial, fun _ => trivial⟩, ⟨.inl trivial, fun _ => ⟨.inl trivial, fun _ => ⟨.inl trivial, fun _ => trivial⟩⟩⟩]
  · rw [if_neg c]; exact ⟨.inr ⟨_, rfl⟩, fun _ => trivial⟩
def Unread (made : List (Tagging G)) (T : Tab (Below G)) : Prop := ∀ x ∉ made, ∀ n, T (echoAt x n) = none
theorem Unread.put {made} (T : Tab (Below G)) (z v) (n : NoEcho z) (h : Unread made T) : Unread made (MoulinMajority.Linking.Guess.put T z v) := fun x m k => by
  rw [put_ne _ _ fun u => by cases u; exact n]; exact h x m k
theorem Unread.made {made} {x : Tagging G} (m : x ∈ made) (T : Tab (Below G)) (z v)
    (n : NoEcho z ∨ ∃ n, z = echoAt x n) (h : Unread made T) : Unread made (MoulinMajority.Linking.Guess.put T z v) := fun ⟨_, _, _, _, _⟩ u k => by
  rw [put_ne _ _ fun c => by cases c; exact n.elim id fun ⟨_, c⟩ => by obtain ⟨_, _, _, _, _⟩ := x; cases c; exact u m]; exact h _ u k
/-- The state after a first close without ideal seals. -/
def Mid.closedBy (i : Party G) (κ : Ring G) (l : Label) (v : Dig) (S : Finset (Party G)) : Mid G := if s.Gave l v i then s else
  { s with formed := ((l, v, i), S, κ) :: s.formed
           fresh := ((others S i).filter fun j => j ∉ G.corrupt ∧ ¬ s.Met l v j i (κ j)).map (v, ·, i) ++ s.fresh }
theorem close_plain (e : s.held = []) (i) (κ : Ring G) (l v S last m) : s.close false i κ l v S last m =
    (·, s.closedBy i κ l v S) <$> (wantPrim i s.keys κ (.close l v S last m)).via lowly := by
  have a : ((others S i).mapM fun j => using' s.keys i j (κ j) κ.new (.mark l i j v)).via lowly = (others S i).mapM fun j => s.mark i κ l j true v :=
    (via_mapM ..).trans (congrArg (List.mapM · _) (funext fun j => low_out s i κ l j v))
  have a' : ((others S i).mapM fun j => using' s.keys i j (κ j) κ.new (.mark l j i v)).via lowly = (others S i).mapM fun j => s.mark i κ l j false v :=
    (via_mapM ..).trans (congrArg (List.mapM · _) (funext fun j => low_in s i κ l j v))
  refine Eq.trans ?_ (congrArg (_ <$> ·) ((Hop.via_bind ..).trans (congr (congrArg _ a) (funext fun give =>
    (Hop.via_bind ..).trans (congr (congrArg _ a') rfl))))).symm
  rw [Mid.close, _root_.map_bind]
  refine congrArg _ (funext fun give => ?_)
  rw [_root_.map_bind]
  refine congrArg _ (funext fun due => ?_)
  by_cases g : s.Gave l v i <;> cases last <;>
    simp only [Mid.closedBy, g, if_true, if_false, pure_bind, e, Bool.false_eq_true, false_and, List.lookup_nil, Option.elim_none, List.append_nil,
      List.nil_append, Hop.via_bind, via_mapM, _root_.map_bind, map_pure] <;> rfl
theorem only_close (i κ l v S last m) : Only NoEcho ((wantPrim i s.keys κ (.close l v S last m)).via lowly) := by
  simp only [wantPrim, Hop.via_bind, via_mapM]
  refine (Only.mapM' (fun j => by rw [low_out]; exact only_mark ..) _).bind fun _ => (Only.mapM' (fun j => by rw [low_in]; exact only_mark ..) _).bind fun _ => ?_
  cases last
  · exact ⟨trivial, fun _ => trivial⟩
  · simp only [if_true, Hop.via_bind, via_mapM]
    exact (Only.mapM' (fun _ => by exact ⟨trivial, fun _ => trivial⟩) _).bind fun _ => ⟨trivial, fun _ => trivial⟩
def checking : Svc G → Bool := (· matches .wish _ (.old _ (.check ..)))
def Fits' (K : Thin G × Learnt G) (T : Tab (Below G)) (t : Mid G) : Prop :=
  (t.keys = K.1.1 ∧ t.knows = K.1.2 ∧ t.learnt = K.2) ∧ t.held = [] ∧ Unread t.made T
end MoulinHelped.Sealed.OnBytes.ChosenMoves
