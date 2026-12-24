import MoulinHelped.Sealed.OnBytes.Keys.Proof.TablesThinVault
import MoulinHelped.Sealed.OnBytes.Proof.TablesDraw
import MoulinHelped.Sealed.OnBytes.Proof.TablesEcho
/-! # The service over keys and the vault, as plain calls at level 0 -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Keys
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
  | .seeds i s th => do o (.inl (.inl (.inr (.seeds (← secretIn o c i s) th i))))
  | .send i s t j => do o (.inr (.encaps j (← o (.inl (.inr (.coins (← secretIn o c i s) t i j))))))
  | .encaps j m => o (.inr (.encaps j m))
  | .reveal j y => o (.inr (.secret j y))
  | .half a b h => halfIn o a b h
  | .eval h u => do u.read (fun x => o (.inl (.inl (.inr x)))) (fun x => o (.inl (.inr x))) (← keyIn' o c u.pair h)
end
abbrev Named' (G : Setup) : (Oracle G ⊕ Kem G) ⊕ Holder G → Type := Two (RealAns G) fun _ => Dig
def byName (x : Prim G) : Prog _ (Named' G) x.Ans := inside (fun z => .ask (.inl z) .ret) (fun h => .ask (.inr h) .ret) x
def plainly (f : Holder G → Dig) (x : Prim G) : Real G x.Ans := inside (fun z => .ask z .ret) (fun h => .ret (f h)) x
def spot : (Oracle G ⊕ Kem G) ⊕ Holder G → WideAt G
  | .inl (.inl (.inl (.inl z))) => .inl (.inr z) | .inl (.inl (.inl (.inr x))) => .inl (.inl (.inl (.base x)))
  | .inl (.inl (.inr x)) => .inl (.inl (.inr (.base x))) | .inl (.inr (.encaps j m)) => .inl (.inl (.inr (.made j m)))
  | .inl (.inr (.secret j y)) => .inl (.inl (.inr (.secret j y))) | .inr (.inl p) => .inr (.key none p) | .inr (.inr i) => .inr (.hedge i)
def spotAs : (z : (Oracle G ⊕ Kem G) ⊕ Holder G) → Wide G (spot z) → Named' G z
  | .inl (.inl (.inl (.inl _))), y | .inl (.inl (.inl (.inr _))), y | .inl (.inl (.inr _)), y | .inl (.inr (.encaps ..)), y
  | .inl (.inr (.secret ..)), y | .inr (.inl _), y | .inr (.inr _), y => y
theorem names_le (P : Prims G Bool) : avg (unif (Holder G → Dig)) (fun f => lazy (realLaw G) (P.via (plainly f)) (fun _ => none) true) ≤
    lazy (wideLaw G) (P.via (direct 0)) (fun _ => none) true := by
  have inj : Injective (spot (G := G)) := by
    rintro ((((a | a) | a) | (⟨_, _⟩ | ⟨_, _⟩)) | a | a) ((((b | b) | b) | (⟨_, _⟩ | ⟨_, _⟩)) | b | b) u <;> cases u <;> rfl
  have r := tools.tables.1 _ _ _ _ _ (laws (realLaw G) fun _ : Holder G => unif Dig) (wideLaw G) spot spotAs (P.via byName) inj fun z => by
    rcases z with (((a | a) | a) | (⟨_, _⟩ | ⟨_, _⟩)) | a | a <;> exact PMF.map_id _
  refine le_trans (avg_le_avg fun f _ => le_of_eq ?_) ((lazy_names (realLaw G) (P.via byName)).trans (le_of_eq (congrArg (fun q : PMF Bool => q true) (r.symm.trans ?_))))
  · rw [via_twice]
    refine congrArg (fun h => lazy (realLaw G) (P.via h) (fun _ => none) true) (funext fun x => ?_)
    rcases x with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨_ | _, _ | ⟨⟨⟩⟩⟩ <;> rfl
  · rw [via_twice]
    refine congrArg (fun h => lazy (wideLaw G) (P.via h) fun _ => none) (funext fun x => ?_)
    rcases x with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨_ | _, _ | ⟨⟨⟩⟩⟩ <;> rfl

/-! ## Secrets that a party may read -/
theorem serve_free {i : Party G} {l : Knows G} {p : Real G α} (h : Only (fun | .inl _ => True | .inr (.secret j y) => i = j ∨ (some i, j, y) ∈ l | _ => False) p) :
    p.serve (linkedAt i) l = (·, l) <$> p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b (h b))
  | ask x k ih =>
    rcases x with z | ⟨j, m⟩ | ⟨j, y⟩
    · exact congrArg (Prog.ask (Sum.inl z)) (funext fun y => ih y (h.2 y))
    · exact h.1.elim
    · show kemAt (some i) (.secret j y) l >>= _ = _
      rw [kemAt, if_pos (h.1.imp_left (congrArg some))]
      exact congrArg (Prog.ask (Sum.inr (Kem.secret j y))) (funext fun y => ih y (h.2 y))
theorem only_mapM {Z A : Type} {V : Z → Type} {P : Z → Prop} {f : A → Prog Z V α} (l : List A) (a : ∀ x ∈ l, Only P (f x)) : Only P (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons x l ih => rw [List.mapM_cons]; exact (a x (.head _)).bind fun _ => (ih fun y m => a y (.tail _ m)).bind fun _ => trivial
theorem only_lift {P : Oracle G ⊕ Kem G → Prop} (h : ∀ z, P (.inl z)) (p : Prog (OnBytes.Oracle G) (OnBytes.Oracle.Ans G) α) :
    Only P (p.via fun z => (.ask (.inl (.inl z)) .ret : Real G _)) := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask x k ih => exact ⟨h _, ih⟩
/-- What Owned asks of a call, and the list after it. -/
def Mine : Svc G → List (Party G × Party G × Ct) → Prop
  | .wish i (.old κ x), l => ∀ j ∈ peers i x, ∀ h ∈ κ j, (i, j, h.from i j) ∈ l
  | .wish i (.flow j h _ _), l => ∀ h' ∈ h, (i, j, h'.from i j) ∈ l
  | _, _ => True
def grow : (x : Svc G) → x.Ans → List (Party G × Party G × Ct) | .wish i (.send _ _ j), c => [(i, j, c)] | _, _ => []
theorem Owned.ask {x : Svc G} {k : x.Ans → Served G α} {l} (h : Owned (.ask x k) l) : Mine x l ∧ ∀ r, Owned (k r) (grow x r ++ l) := by
  rcases x with _ | _ | _ | _ | _ | _ | _ | ⟨i, _ | _ | _ | _ | _⟩
  case wish.old => exact ⟨fun j m h' u => (h.1 j m h' u).2, h.2⟩
  case wish.flow => exact ⟨fun h' u => (h.1 h' u).2, h.2⟩
  all_goals exact ⟨trivial, h⟩
theorem wish_free (i : Party G) (sp hd) (x : Wish G) {l} {kn : Knows G} (m : Mine (.wish i x) l) (e : ∀ y ∈ l, (some y.1, y.2) ∈ kn) :
    (x.real i sp hd).serve (linkedAt i) kn = (fun y => (y, (grow (.wish i x) y).map (fun z => (some z.1, z.2)) ++ kn)) <$> x.real i sp hd := by
  have key (j) (h : Option (Handle G)) (u : ∀ h' ∈ h, (i, j, h'.from i j) ∈ l) :
      Only (fun | .inl _ => True | .inr (.secret j y) => i = j ∨ (some i, j, y) ∈ kn | _ => False) (keyOf i sp j h) := by
    rcases h with _ | h
    · trivial
    · exact ⟨.inr (e _ (u h rfl)), fun _ => ⟨trivial, fun _ => ⟨.inl rfl, fun _ => ⟨trivial, fun _ => trivial⟩⟩⟩⟩
  cases x with
  | send => rfl
  | cts | wide => rfl
  | old κ x => exact serve_free ((only_mapM _ fun j u => (key j _ (m j u)).map _).bind fun _ => only_lift (fun _ => trivial) _)
  | flow j h rid out =>
    refine serve_free ((key j h m).bind fun _ => ⟨trivial, fun _ => ?_⟩)
    exact ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩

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
  | none => sp j | some h => fun k => halfOf g i j h k ^^^ halfOf g j i h k
theorem fixed_keys (i : Party G) (sp) (κ : Ring G) (l : List (Party G)) :
    fixed g (l.mapM fun j => (j, ·) <$> keyOf i sp j (κ j)) = fixed g (pure (l.map fun j => (j, valueOf g i sp j (κ j))) : Real G _) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.mapM_cons]
    refine (fixed_then g (p' := pure (x, valueOf g i sp x (κ x))) (by cases κ x <;> rfl) fun _ => fixed_then g ih fun _ => rfl).trans rfl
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
theorem fixed_using (j h) (u : Locked G) (e : u.pair = pairOf i j) : fixed g ((locking K i j h u).via (plainly f)) =
    fixed g (u.read point more (valueOf g i (fun j => (mix K f).1 (pairOf i j)) j h)) := by
  unfold locking; split_ifs with c
  · rcases h with _ | h
    · rw [valueOf, show (mix K f).1 (pairOf i j) = _ from if_neg fun u => shut_pair.1 u (.inr c)]; rcases u with u | ⟨⟨⟩⟩ <;> rfl
    · rcases u with u | ⟨⟨⟩⟩ <;> rfl
  · rcases h with _ | h
    · rw [valueOf, show (mix K f).1 (pairOf i j) = _ from if_pos (shut_pair.2 (not_or.2 ⟨hi, c⟩)), ← e]; rcases u with u | ⟨⟨⟩⟩ <;> rfl
    · refine Eq.trans (b := fixed g (u.read point more fun k => halfOf g u.pair.1 u.pair.2 h k ^^^ halfOf g u.pair.2 u.pair.1 h k)) (by rcases u with u | ⟨⟨⟩⟩ <;> rfl) ?_
      rw [e, valueOf]
      unfold pairOf
      rcases le_total i j with l | l
      · rw [min_eq_left l, max_eq_right l]
      · rw [min_eq_right l, max_eq_left l]; exact congrArg (fun k => fixed g (u.read point more k)) (funext fun _ => xor_swap ..)
theorem fixed_want (κ : Ring G) (x : Want G) (keys : Party G → Dig) (e : ∀ j ∈ peers i x, keys j = valueOf g i (fun j => (mix K f).1 (pairOf i j)) j (κ j)) :
    fixed g ((wantPrim i K κ x).via (plainly f)) = fixed g ((x.real i keys (f (.inr i))).via fun z => (.ask (.inl (.inl z)) .ret : Real G _)) := by
  have one (j) (m : j ∈ peers i x) (u : Keyed G) (w : duo u = pairOf i j) : fixed g ((using' K i j (κ j) u).via (plainly f)) =
      fixed g ((at' (.keyed (keys j) u)).via fun z => (.ask (.inl (.inl z)) .ret : Real G _)) := by rw [fixed_using g K f hi j _ (.inl u) w, e j m]; rfl
  have pd (v s) (m : ∀ j ∈ others s i, j ∈ peers i x) : fixed g ((padOf i s fun j => using' K i j (κ j) (.pad v (pairOf i j))).via (plainly f)) =
      fixed g ((padOf i s fun j => at' (.keyed (keys j) (.pad v (pairOf i j)))).via fun z => (.ask (.inl (.inl z)) .ret : Real G _)) := by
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
theorem fixed_wish (x : Wish G) : fixed g ((x.prim i K).via (plainly f)) = fixed g (x.real i (fun j => (mix K f).1 (pairOf i j)) ((mix K f).2 i)) := by
  rw [show (mix K f).2 i = f (.inr i) from if_neg hi]
  cases x with
  | cts | send | wide => rfl
  | old κ x =>
    refine Eq.trans ?_ (fixed_then g (fixed_keys g i _ κ _) fun _ => rfl).symm
    exact fixed_want g K f hi κ x _ fun j m => lookup_pairs m _
  | flow j h rid out =>
    simp only [Wish.prim, Wish.real, Hop.via_bind]
    refine (fixed_then g (fixed_using g K f hi j h (.inl (.run rid (pairOf i j))) rfl) fun _ => fixed_then g rfl fun _ =>
      fixed_then g (fixed_using g K f hi j h (.inl (.pad rid _)) (by cases out; exacts [pair_swap .., rfl])) fun _ => rfl).trans ?_
    cases h <;> cases out <;> rfl
omit hi
/-- Honest senders know their ciphertexts, and the adversary knows the same on both sides. -/
def Alike (l : List (Party G × Party G × Ct)) (kn kn' : Knows G) : Prop :=
  (∀ y ∈ l, (some y.1, y.2) ∈ kn) ∧ ∀ c y, (∀ i ∈ c, i ∈ G.corrupt) → ((c, y) ∈ kn ↔ (c, y) ∈ kn')
theorem thin_step (x : Svc G) {l kn kn'} (nb : ¬ x.bad) (m : Mine x l) (A : Alike l kn kn') : ∃ (q : PMF x.Ans) (a b : x.Ans → Knows G),
    fixed g (withCells x (mix K f, kn)) = q.map (fun y => (y, mix K f, a y)) ∧
    fixed g ((thinning x (K, kn')).via (plainly f)) = q.map (fun y => (y, K, b y)) ∧ ∀ y, Alike (grow x y ++ l) (a y) (b y) := by
  have plain (y : x.Ans) (e : fixed g (withCells x (mix K f, kn)) = .pure (y, mix K f, kn)) (e' : fixed g ((thinning x (K, kn')).via (plainly f)) = .pure (y, K, kn'))
      (w : ∀ y, grow x y = []) : ∃ (q : PMF x.Ans) (a b : x.Ans → Knows G), fixed g (withCells x (mix K f, kn)) = q.map (fun y => (y, mix K f, a y)) ∧
      fixed g ((thinning x (K, kn')).via (plainly f)) = q.map (fun y => (y, K, b y)) ∧ ∀ y, Alike (grow x y ++ l) (a y) (b y) :=
    ⟨.pure y, fun _ => kn, fun _ => kn', by rw [e, PMF.pure_map], by rw [e', PMF.pure_map], fun y => by rw [w y]; exact A⟩
  cases x with
  | ora | side | ask | more => exact plain _ rfl rfl fun _ => rfl
  | key p =>
    refine plain _ rfl ?_ fun _ => rfl
    by_cases h : Shut p
    · simp only [thinning, if_pos h]; rfl
    · simp only [thinning, if_neg h, show (mix K f).1 p = K.1 p from if_neg h]; rfl
  | hedge i =>
    refine plain _ rfl ?_ fun _ => rfl
    by_cases h : i ∈ G.corrupt
    · simp only [thinning, if_pos h, show (mix K f).2 i = K.2 i from if_pos h]; rfl
    · simp only [thinning, if_neg h]; rfl
  | kem c x =>
    have hc : ∀ i ∈ c, i ∈ G.corrupt := by simpa [Svc.bad] using nb
    cases x with
    | encaps j y =>
      exact ⟨.pure (g (.inr (.encaps j y))), fun y => (c, j, y) :: kn, fun y => (c, j, y) :: kn', by rw [PMF.pure_map]; rfl, by rw [PMF.pure_map]; rfl,
        fun y => ⟨fun z u => .tail _ (A.1 z u), fun c' z u => by rw [List.mem_cons, List.mem_cons, A.2 c' z u]⟩⟩
    | secret j y =>
      by_cases a : c = some j ∨ (c, j, y) ∈ kn
      · exact plain (g (.inr (.secret j y))) (by rw [withCells, kemAt, if_pos a]; rfl)
          (by rw [thinning, if_pos (a.imp_right (A.2 c _ hc).1)]; rfl) fun _ => rfl
      · exact plain 0 (by rw [withCells, kemAt, if_neg a]; rfl) (by rw [thinning, if_neg fun u => a (u.imp_right (A.2 c _ hc).2)]; rfl) fun _ => rfl
  | wish i x =>
    have hi : i ∉ G.corrupt := by simpa [Svc.bad] using nb
    refine ⟨fixed g (x.real i (fun j => (mix K f).1 (pairOf i j)) ((mix K f).2 i)), fun y => (grow (.wish i x) y).map (fun z => (some z.1, z.2)) ++ kn, fun _ => kn',
      ?_, ?_, fun y => ⟨fun z u => ?_, fun c z u => ?_⟩⟩
    · rw [withCells, wish_free i _ _ x m A.1, Functor.map_map, fixed_map]
    · rw [thinning, Hop.via_map, fixed_map, fixed_wish g K f hi]
    · exact (List.mem_append.1 u).elim (fun u => List.mem_append_left _ (List.mem_map.2 ⟨z, u, rfl⟩)) fun u => List.mem_append_right _ (A.1 z u)
    · rw [List.mem_append, ← A.2 c z u]
      refine or_iff_right fun w => ?_
      obtain ⟨y', w', e⟩ := List.mem_map.1 w
      clear w
      cases e
      have : y'.1 = i := by
        cases x with
        | send => exact congrArg Prod.fst (List.mem_singleton.1 w')
        | _ => cases w'
      exact hi (this ▸ u _ rfl)
theorem thin_fixed (p : Served G Bool) : ∀ l kn kn', Law.Calls Svc.bad p 0 → Owned p l → Alike l kn kn' →
    fixed g (p.serve withCells (mix K f, kn) >>= fun r => pure r.1) true ≤
      fixed g ((p.serve thinning (K, kn') >>= fun r => pure r.1).via (plainly f)) true := by
  induction p with
  | ret a => exact fun _ _ _ _ _ _ => le_rfl
  | draw q k ih =>
    intro l kn kn' c o A
    exact (bind_true ..).trans_le ((avg_le_avg fun b hb => ih b l kn kn' (c b hb) (o b hb) A).trans (bind_true ..).ge)
  | ask x k ih =>
    intro l kn kn' c o A
    obtain ⟨q, a, b, e, e', A'⟩ := thin_step g K f x (by simpa using c.1) o.ask.1 A
    show fixed g ((withCells x _ >>= _) >>= _) true ≤ fixed g (Prog.via _ ((thinning x _ >>= _) >>= _)) true
    rw [LawfulMonad.bind_assoc, LawfulMonad.bind_assoc, Hop.via_bind, fixed_bind, fixed_bind, e, e', bind_true, bind_true, avg_map, avg_map]
    exact avg_le_avg fun y _ => ih y _ _ _ (by simpa using c.2 y) (o.ask.2 y) (A' y)
theorem thin_run (B) : (thin G).run B () = .draw (unif (Keys G)) fun K => (B ()).serve thinning (K, []) >>= fun r => pure r.1 := by
  refine Eq.trans ?_ (aside_alone (thin G).ν (Hop.play (.draw (unif (Keys G)) fun K => .ret ((), K, [])) thinning (fun b _ => pure b) B))
  rw [alone, via_play]; rfl
theorem thinned : Thinned := fun G B nb o => by
  have : ∀ z, Countable (RealAns G z) := fun z => by
    rcases z with z | z
    · exact countable_oracle z
    · cases z <;> infer_instance
  refine (keyed_le B).trans ?_
  rw [celled, primed, chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ((lazy_drawn ..).trans_le ((avg_mix _).trans_le (le_trans ?_
    ((names_le ((thin G).run B ())).trans_eq (congrArg (fun p => lazy (wideLaw G) p (fun _ => none) true) ?_)))))
  · refine avg_le_avg fun f _ => ?_
    rw [thin_run]
    refine le_of_le_of_eq (avg_le_avg fun K _ => ?_) (lazy_drawn ..).symm
    have := lazy_le (realLaw G) _ _ (pure false) 1 0 fun g => by
      rw [one_mul, add_zero]; exact (thin_fixed g K f (B ()) [] [] [] nb o ⟨nofun, fun _ _ _ => Iff.rfl⟩).trans le_self_add
    rw [lazy_pure, one_mul] at this
    exact this.trans_eq (by simp)
  · show _ = Prog.serve _ ((thin G).run B ()) () >>= _
    rw [serve_plain, bind_map_left]; exact (bind_pure _).symm
end MoulinHelped.Sealed.OnBytes.Keys
