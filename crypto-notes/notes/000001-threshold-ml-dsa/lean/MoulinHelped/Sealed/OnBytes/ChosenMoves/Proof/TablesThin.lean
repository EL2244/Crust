import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.TablesThinVault
import MoulinHelped.Sealed.OnBytes.Proof.TablesDraw
import MoulinHelped.Sealed.OnBytes.Proof.TablesEcho
/-! # The service over keys and the vault, as plain calls at level 0 -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof MoulinHelped.Threshold
open scoped ENNReal
variable {G : Setup} {α β : Type}
attribute [local irreducible] pairOf

/-! ## Level 0 over any calls of the oracles and of names -/
section
variable {Z : Type} {V : Z → Type} (o : (z : Oracle G ⊕ Kem G) → Prog Z V (RealAns G z)) (c : Holder G → Prog Z V Dig)
def drawIn (i : Party G) (s : Source) : Prog Z V Dig := do o (.inl (.inl (.inr (.draw (← c (.inr i)) s))))
def secretIn (i : Party G) (s : Source) : Prog Z V Dig := do o (.inl (.inl (.inr (.secret (← drawIn o c i s) i (s.1 % 2 ^ 64)))))
def halfIn (a b : Party G) (h : Handle G) : Prog Z V Dig := do o (.inl (.inr (.half (← o (.inr (.secret b (h.from a b)))) a b h)))
def keyIn' (p : Party G × Party G) : Option (Handle G) → Prog Z V Dig
  | none => c (.inl p)
  | some h => do let u ← halfIn o p.1 p.2 h; let v ← halfIn o p.2 p.1 h; pure fun n => u n ^^^ v n
def inside : (x : Prim G) → Prog Z V x.Ans
  | .ora z | .side z => o (.inl (.inl (.inl z)))
  | .ask x => o (.inl (.inl (.inr x)))
  | .more x => o (.inl (.inr x))
  | .nonce i s => do o (.inl (.inl (.inr (.nonce (← drawIn o c i s) i (s.1 % 2 ^ 64)))))
  | .seeds i s th => do o (.inl (.inl (.inr (.seeds (← secretIn o c i s) th (G.point i)))))
  | .send i s t j => do o (.inr (.encaps j (← o (.inl (.inr (.coins (← secretIn o c i s) t i j))))))
  | .encaps j m => o (.inr (.encaps j m))
  | .reveal j y => o (.inr (.secret j y))
  | .half a b h => halfIn o a b h
  | .eval h u R => do u.read (fun x => o (.inl (.inl (.inr x)))) (fun x => o (.inl (.inr x))) (← keyIn' o c u.pair h) h R
end
abbrev Named' (G : Setup) : (Oracle G ⊕ Kem G) ⊕ Holder G → Type := Two (RealAns G) fun _ => Dig
def byName (x : Prim G) : Prog _ (Named' G) x.Ans := inside (fun z => .ask (.inl z) .ret) (fun h => .ask (.inr h) .ret) x
def plainly (f : Holder G → Dig) (x : Prim G) : Real G x.Ans := inside (fun z => .ask z .ret) (fun h => .ret (f h)) x
def site : (Oracle G ⊕ Kem G) ⊕ Holder G → WideAt G
  | .inl (.inl (.inl (.inl z))) => .inl (.inr z) | .inl (.inl (.inl (.inr x))) => .inl (.inl (.inl (.base x)))
  | .inl (.inl (.inr x)) => .inl (.inl (.inr (.base x))) | .inl (.inr (.encaps j m)) => .inl (.inl (.inr (.made j m)))
  | .inl (.inr (.secret j y)) => .inl (.inl (.inr (.secret j y))) | .inr (.inl p) => .inr (.key none p) | .inr (.inr i) => .inr (.hedge i)
def siteAs : (z : (Oracle G ⊕ Kem G) ⊕ Holder G) → Wide G (site z) → Named' G z
  | .inl (.inl (.inl (.inl _))), y | .inl (.inl (.inl (.inr _))), y | .inl (.inl (.inr _)), y | .inl (.inr (.encaps ..)), y
  | .inl (.inr (.secret ..)), y | .inr (.inl _), y | .inr (.inr _), y => y
/-! ## Secrets that a party may read -/
theorem only_mapM {Z A : Type} {V : Z → Type} {P : Z → Prop} {f : A → Prog Z V α} (l : List A) (a : ∀ x ∈ l, Only P (f x)) : Only P (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons x l ih => rw [List.mapM_cons]; exact (a x (.head _)).bind fun _ => (ih fun y m => a y (.tail _ m)).bind fun _ => trivial
/-- How party i reads the points of OnBytes/Process under the names κ. -/
def reading (i : Party G) (κ : Ring G) : (z : OnBytes.Oracle G) → Real G (OnBytes.Oracle.Ans G z)
  | .inl z => .ask (.inl (.inl (.inl z))) .ret | .inr y => unspot i κ y <$> point (spot i κ y)
theorem real_old (i : Party G) (sp hd) (κ : Ring G) (x : Want G) : Wish.real i sp hd (.old κ x) =
    ((peers i x).mapM fun j => (j, ·) <$> keyOf i sp j (κ j)) >>= fun l => (x.real i (fun j => (l.lookup j).getD 0) hd).via (reading i κ) := rfl
theorem only_lift {P : Oracle G ⊕ Kem G → Prop} (h : ∀ z, P (.inl z)) (i κ) (p : Prog (OnBytes.Oracle G) (OnBytes.Oracle.Ans G) α) :
    Only P (p.via (reading i κ)) := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask x k ih => cases x <;> exact ⟨h _, fun _ => ih _⟩
theorem peer_eq {i j : Party G} {u : Keyed G} (e : duo u = pairOf i j) : peer i u = j := by
  have two (a b : Party G) (e : pairOf a b = pairOf i j) : (if a = i then b else a) = j := by
    unfold pairOf at e; obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    rcases le_total a b with l | l <;> rcases le_total i j with l' | l' <;>
      simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, l, l'] at e₁ e₂ <;> subst e₁ e₂ <;> split_ifs with c <;> first | rfl | exact c | exact c.symm | exact absurd rfl c
  rcases u with ⟨_, a, b⟩ | _ | _ | ⟨_, a, b⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (a, b) = (min i j, max i j) from e.trans (by unfold pairOf; rfl))
    show (if min i j = i then max i j else min i j) = j
    rcases le_total i j with l | l
    · rw [min_eq_left l, max_eq_right l, if_pos rfl]
    · rw [min_eq_right l, max_eq_left l]; split_ifs with c; exacts [c.symm, rfl]
  all_goals exact two _ _ e
/-- What Owned asks of a call, and the list after it. -/
def Mine : Svc G → List (Party G × Party G × Ct) → Prop
  | .wish i (.old κ x), l => ∀ j ∈ peers i x, ∀ h ∈ κ j, j ∈ G.corrupt ∨ (i, j, h.from i j) ∈ l
  | .wish i (.flow j h ..), l => ∀ h' ∈ h, j ∈ G.corrupt ∨ (i, j, h'.from i j) ∈ l
  | _, _ => True
def grow : (x : Svc G) → x.Ans → List (Party G × Party G × Ct) | .wish i (.send _ _ j), c => [(i, j, c)] | _, _ => []
theorem Owned.ask {x : Svc G} {k : x.Ans → Served G α} {l} (h : Owned (.ask x k) l) : Mine x l ∧ ∀ r, Owned (k r) (grow x r ++ l) := by
  rcases x with _ | _ | _ | _ | _ | _ | _ | ⟨i, _ | _ | _ | _ | _ | _⟩
  case wish.old => exact ⟨fun j m h' u => (h.1 j m h' u).2, h.2⟩
  case wish.flow => exact ⟨fun h' u => (h.1 h' u).2, h.2⟩
  all_goals exact ⟨trivial, h⟩
/-! ## At a fixed table -/
variable (g : (z : Oracle G ⊕ Kem G) → RealAns G z)
theorem fixed_then {p p' : Real G α} {k k' : α → Real G β} (h : fixed g p = fixed g p') (h' : ∀ a, fixed g (k a) = fixed g (k' a)) :
    fixed g (p >>= k) = fixed g (p' >>= k') := by rw [fixed_bind, fixed_bind, h, funext h']
theorem fixed_list {A : Type} {f f' : A → Real G α} (l : List A) (h : ∀ x ∈ l, fixed g (f x) = fixed g (f' x)) : fixed g (l.mapM f) = fixed g (l.mapM f') := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.mapM_cons, List.mapM_cons]
    exact fixed_then g (h x (.head _)) fun _ => fixed_then g (ih fun y m => h y (.tail _ m)) fun _ => rfl
def halfOf (a b : Party G) (h : Handle G) : Dig := g (.inl (.inr (.half (g (.inr (.secret b (h.from a b)))) a b h)))
def valueOf (i : Party G) (sp : Party G → Dig) (j : Party G) : Option (Handle G) → Dig
  | none => sp j
  | some h => if j ∈ G.corrupt then fun k => g (.inl (.inr (.half h.1.2 i j h.bare))) k ^^^ halfOf g j i h.bare k else fun k => halfOf g i j h k ^^^ halfOf g j i h k
theorem fixed_key (i : Party G) (sp j h) : fixed g (keyOf i sp j h) = fixed g (pure (valueOf g i sp j h) : Real G _) := by
  cases h with
  | none => rfl
  | some h => rw [keyOf, valueOf]; split_ifs <;> rfl
theorem fixed_keys (i : Party G) (sp) (κ : Ring G) (l : List (Party G)) :
    fixed g (l.mapM fun j => (j, ·) <$> keyOf i sp j (κ j)) = fixed g (pure (l.map fun j => (j, valueOf g i sp j (κ j))) : Real G _) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.mapM_cons]
    refine (fixed_then g (p' := pure (x, valueOf g i sp x (κ x))) (by rw [fixed_map, fixed_key]; exact PMF.pure_map ..) fun _ => fixed_then g ih fun _ => rfl).trans rfl
theorem lookup_pairs {l : List (Party G)} {j} (m : j ∈ l) (v : Party G → Dig) : ((l.map fun j => (j, v j)).lookup j).getD 0 = v j := by
  induction l with
  | nil => cases m
  | cons x l ih =>
    by_cases e : j = x
    · subst e; simp
    · rw [List.map_cons, List.lookup_cons, beq_false_of_ne e]; exact ih (List.mem_of_ne_of_mem e m)
theorem xor_swap (a b : Fin 256) : a ^^^ b = b ^^^ a := Fin.ext (by simp [Fin.xor_val, Nat.xor_comm])
variable (K : Keys G) (f : Holder G → Dig) {i : Party G} (hi : i ∉ G.corrupt)
include hi
theorem fixed_using (j h R) (u : Locked G) (e : u.pair = pairOf i j) : fixed g ((locking K i j h R u).via (plainly f)) =
    fixed g (u.read point more (valueOf g i (fun j => (mix K f).1 (pairOf i j)) j h) h R) := by
  unfold locking; split_ifs with c
  · rcases h with _ | h
    · rw [valueOf, show (mix K f).1 (pairOf i j) = _ from if_neg fun u => shut_pair.1 u (.inr c)]; rcases u with (_ | _ | _ | _) | ⟨⟨⟩⟩ <;> rfl
    · rw [valueOf, if_pos c]; rcases u with (_ | _ | _ | _) | ⟨⟨⟩⟩ <;> rfl
  · rcases h with _ | h
    · rw [valueOf, show (mix K f).1 (pairOf i j) = _ from if_pos (shut_pair.2 (not_or.2 ⟨hi, c⟩)), ← e]; rcases u with (_ | _ | _ | _) | ⟨⟨⟩⟩ <;> rfl
    · refine Eq.trans (b := fixed g (u.read point more (fun k => halfOf g u.pair.1 u.pair.2 h k ^^^ halfOf g u.pair.2 u.pair.1 h k) (some h) R)) (by rcases u with (_ | _ | _ | _) | ⟨⟨⟩⟩ <;> rfl) ?_
      rw [e, valueOf, if_neg c]
      unfold pairOf
      rcases le_total i j with l | l
      · rw [min_eq_left l, max_eq_right l]
      · rw [min_eq_right l, max_eq_left l]; exact congrArg (fun k => fixed g (u.read point more k (some h) R)) (funext fun _ => xor_swap ..)
theorem fixed_want (κ : Ring G) (x : Want G) (keys : Party G → Dig) (e : ∀ j ∈ peers i x, keys j = valueOf g i (fun j => (mix K f).1 (pairOf i j)) j (κ j)) :
    fixed g ((wantPrim i K κ x).via (plainly f)) = fixed g ((x.real i keys (f (.inr i))).via (reading i κ)) := by
  have one (j) (m : j ∈ peers i x) (u : Keyed G) (w : duo u = pairOf i j) : fixed g ((using' K i j (κ j) κ.new u).via (plainly f)) =
      fixed g ((at' (.keyed (keys j) u)).via (reading i κ)) := by
    rw [fixed_using g K f hi j _ _ (.inl u) w, ← e j m]; obtain rfl := peer_eq w; cases u <;> rfl
  have pd (v s) (m : ∀ j ∈ others s i, j ∈ peers i x) : fixed g ((padOf i s fun j => using' K i j (κ j) κ.new (.pad v (pairOf i j))).via (plainly f)) =
      fixed g ((padOf i s fun j => at' (.keyed (keys j) (.pad v (pairOf i j)))).via (reading i κ)) := by
    simp only [padOf, Hop.via_map, fixed_map, via_mapM]
    exact congrArg _ (fixed_list g (others s i) fun j w => by rw [fixed_map, fixed_map, one j (m j w) (.pad v (pairOf i j)) (duo_pad ..)])
  cases x with
  | ora | hash | pub | nonce | seeds => rfl
  | runKey j | tag j => exact one j (.head _) _ rfl
  | check j th x y =>
    simp only [wantPrim, Want.real, Hop.via_map, fixed_map]; rw [one j (.head _) (.echo j i th x) (pair_swap ..)]
  | expects v j y =>
    simp only [wantPrim, Want.real, Hop.via_map, fixed_map]; rw [one j (.head _) (.mark .view j i v) (pair_swap ..)]
  | due v s y =>
    simp only [wantPrim, Want.real, Hop.via_map, fixed_map, via_mapM]
    exact congrArg _ (fixed_list g (others s i) fun j m => one j m (.mark .view j i v) (pair_swap ..))
  | deposit _ v s => exact pd v s fun _ m => m
  | padded v s | verdict v s => simp only [wantPrim, Want.real, Hop.via_map, fixed_map]; rw [pd v s fun _ m => m]
  | close l v s last m =>
    simp only [wantPrim, Want.real, Hop.via_bind, via_mapM]
    refine fixed_then g (fixed_list g _ fun j m => one j m (.mark l i j v) rfl) fun give =>
      fixed_then g (fixed_list g _ fun j m => one j m (.mark l j i v) (pair_swap ..)) fun due => ?_
    cases last
    · rfl
    · simp only [if_true, Hop.via_bind, via_mapM]; rfl
theorem fixed_wish (x : Wish G) (n : ∀ s t j, x ≠ .send s t j) : fixed g ((x.prim i K).via (plainly f)) = fixed g (x.real i (fun j => (mix K f).1 (pairOf i j)) ((mix K f).2 i)) := by
  rw [show (mix K f).2 i = f (.inr i) from if_neg hi]
  cases x with
  | send => exact (n _ _ _ rfl).elim
  | cts | wide | context | cohort => rfl
  | old κ x =>
    rw [real_old]
    refine Eq.trans ?_ (fixed_then g (fixed_keys g i _ κ _) fun _ => rfl).symm
    exact fixed_want g K f hi κ x _ fun j m => lookup_pairs m _
  | flow j h rid out R =>
    simp only [Wish.prim, Wish.real, Hop.via_bind]
    refine (fixed_then g (fixed_using g K f hi j h R (.inl (.run rid (pairOf i j))) rfl) fun _ => fixed_then g rfl fun _ =>
      fixed_then g (fixed_using g K f hi j h R (.inl (.pad rid _)) (by cases out; exacts [pair_swap .., rfl])) fun _ => rfl).trans ?_
    refine Eq.trans ?_ (fixed_then g (fixed_key g i _ j h) fun _ => rfl).symm
    cases out <;> rfl
omit hi
theorem thin_run (B) : (thin G).run B () = .draw (unif (Keys G)) fun K => (B ()).serve thinning (K, []) >>= fun r => pure r.1 := by
  refine Eq.trans ?_ (aside_alone (thin G).ν (Hop.play (.draw (unif (Keys G)) fun K => .ret ((), K, [])) thinning (fun b _ => pure b) B))
  rw [alone, via_play]; rfl
end MoulinHelped.Sealed.OnBytes.ChosenMoves
