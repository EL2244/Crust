import MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem.Proof.CountsFront
import MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem.Proof.CountsBooks
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.TablesHalvesSafe
/-! # Counts and gains of the plain calls -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {α β : Type} {K : MoulinHelped.Kem} {W : Wire G}

/-! ## Safe reads -/
theorem calm {s m : List (Party G × Ct)} {q : Prims G α} (a : Only (Halves.Calm s) q) {k : α → Prims G β} (h : ∀ r, ChosenMoves.Safe (k r) s m) :
    ChosenMoves.Safe (q >>= k) s m := by
  induction q with
  | ret x => exact h x
  | draw p f ih => exact fun b _ => ih b (a b)
  | ask x f ih =>
    have next (r) := ih r (a.2 r)
    cases x with
    | send | encaps | reveal => exact a.1.elim
    | half x y w => exact ⟨a.1.imp_right .inl, next⟩
    | eval w u => exact ⟨a.1, next⟩
    | _ => exact next
theorem safe (k₀ : Keys G) (p : Served G α) : ∀ own kn s m, Law.Calls Svc.bad p 0 → Owned p own → (∀ y ∈ own, y.2 ∈ s) →
    ChosenMoves.Safe (p.serve thinning (k₀, kn) >>= fun r => pure r.1) s m := by
  induction p with
  | ret a => intros; trivial
  | draw q k ih => exact fun own kn s m c o a y hy => ih y own kn s m (c y hy) (o y hy) a
  | ask x k ih =>
    intro own kn s m c o a
    have nb : ¬ x.bad := by simpa using c.1
    have c' (r) : Law.Calls Svc.bad (k r) 0 := by simpa using c.2 r
    have plain (q : Prims G x.Ans) (e : thinning x (k₀, kn) = (·, k₀, kn) <$> q) (w : Only (Halves.Calm s) q) (o : ∀ r, Owned (k r) own) :
        ChosenMoves.Safe ((Prog.ask x k).serve thinning (k₀, kn) >>= fun r => pure r.1) s m := by
      show ChosenMoves.Safe ((thinning x (k₀, kn) >>= _) >>= _) s m
      rw [e, bind_map_left, LawfulMonad.bind_assoc]
      exact calm w fun r => ih r own kn s m (c' r) (o r) a
    cases x with
    | ora z => exact plain (prim (.ora z)) rfl ⟨trivial, fun _ => trivial⟩ o
    | side z => exact plain (prim (.side z)) rfl ⟨trivial, fun _ => trivial⟩ o
    | ask z => exact plain (prim (.ask z)) rfl ⟨trivial, fun _ => trivial⟩ o
    | more z => exact plain (prim (.more z)) rfl ⟨trivial, fun _ => trivial⟩ o
    | key | hedge => exact plain (pure _) rfl trivial o
    | kem w x =>
      cases x with
      | encaps j y => exact fun r => ih r own ((w, j, r) :: kn) s ((j, r) :: m) (c' r) (o r) a
      | secret j y =>
        by_cases u : w = some j ∨ (w, j, y) ∈ kn
        swap; · exact plain (pure 0) (if_neg u) trivial o
        show ChosenMoves.Safe ((thinning _ (k₀, kn) >>= _) >>= _) s m
        rw [thinning, if_pos u]
        exact fun r => ih r own kn s m (c' r) (o r) a
    | wish i x =>
      have hi : i ∉ G.corrupt := by simpa [Svc.bad] using nb
      cases x with
      | old κ x => exact plain _ rfl (Halves.calm_want k₀ hi κ x fun j u h w => (o.1 j u h w).imp_right (Or.imp_right (a _))) o.2
      | cts | context | cohort => exact plain _ rfl ⟨trivial, fun _ => trivial⟩ o
      | wide => exact plain _ rfl ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩⟩ o
      | flow j h rid out =>
        exact plain _ rfl ((Halves.calm_using k₀ hi (fun h' w => (o.1 h' w).imp_right (Or.imp_right (a _))) (u := .run rid (pairOf i j)) rfl).bind fun _ => ⟨trivial, fun _ =>
          (Halves.calm_locking k₀ hi (fun h' w => (o.1 h' w).imp_right (Or.imp_right (a _))) (u := .inl (.pad rid _)) (by cases out; exacts [pair_swap .., rfl])).bind fun _ => trivial⟩) o.2
      | send u w j => exact fun r => ih r _ kn _ m (c' r) (o r) (List.forall_mem_cons.2 ⟨.head _, fun y u => .tail _ (a y u)⟩)

/-! ## The counts of the thin layer -/
/-- Uses of keys cost a, and other calls of oracles b. -/
def spent (G : Setup) (M a b : ℕ) : ℕ := 2 * (a + b) * ((6 * G.n + 2 ^ 10) * M) + (511 * a + 256 * b) * M + (255 * a) * M + (127 * a) * (M + M)
variable {B : Caller (Svc.Ans (G := G))} {M : ℕ}
theorem busy (t : Tame B M) (c : Prim G → Bool) (r : (∀ z, c (.side z) = false) ∧ (∀ i s, c (.nonce i s) = false) ∧ (∀ i s th, c (.seeds i s th) = false) ∧
    (∀ i s t j, c (.send i s t j) = false) ∧ (∀ j m, c (.encaps j m) = false) ∧ ∀ j y, c (.reveal j y) = false) : (thin G).Own Svc.marked (onBelow c) B (spent G M 3 1) :=
  thin_own _ (thin_cost ⟨use_three c, fun _ => Bool.toNat_le _, fun _ => Bool.toNat_le _, r⟩) t (weighs_cost t 3 1)
theorem thin_evals (t : Tame B M) : Law.Calls Prim.evals ((thin G).run B ()) (spent G M 1 0) :=
  thin_calls (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (thin_own _ (thin_cost ⟨use_eval, fun _ => le_rfl, fun _ => le_rfl,
    fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩) t (weighs_cost t 1 0))
theorem thin_halves (t : Tame B M) : Law.Calls Prim.halves ((thin G).run B ()) (spent G M 3 1) :=
  thin_calls (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (busy t _ ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩)
theorem thin_draws (t : Tame B M) : Law.Calls Prim.draws ((thin G).run B ()) (1 * (2 * M) + 1 * (256 * M) + 0 * M) :=
  thin_calls (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (thin_own _ (fun x k _ _ => thin_few (fun _ _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
    (fun _ _ => le_rfl) (fun _ a _ => a) x k) t (weighs_few t 1 1 0))
theorem thin_sends (t : Tame B M) {m} (h : Law.Calls (· matches .wish _ (.send ..)) (B ()) m) : Law.Calls Prim.sends ((thin G).run B ()) m :=
  thin_calls (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (thin_own (Svc.few 0 1 0) (fun x k _ _ => thin_few (fun _ _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
    (fun _ _ => le_rfl) (fun x a _ => by cases x <;> first | rfl | cases a) x k) t ((weighs_of (w₂ := 0) (w₃ := 0) (bad := fun _ => false) (fun x _ => by
      rcases x with _ | _ | _ | _ | _ | _ | _ | ⟨_, ⟨_, x⟩ | _ | _ | _ | _ | _⟩
      rotate_left 7
      · cases x <;> simp [Svc.few]
      all_goals simp [Svc.few]) _ _ 0 0 h (Sessions.calls_none _) (Sessions.calls_none _) (Sessions.calls_none _)).mono (by omega)))
theorem none_of_two {Q : Type} {R : Q → Type} {o o' : Q → Bool} {p : Prog Q R α} (h : Law.Calls o p 0) (h' : Law.Calls o' p 0) : Law.Calls (fun x => o x || o' x) p 0 := by
  induction p with
  | ret => trivial
  | draw q k ih => exact fun b m => ih b (h b m) (h' b m)
  | ask x k ih =>
    have a : o x = false := by simpa using h.1
    have b : o' x = false := by simpa using h'.1
    exact ⟨by simp [a, b], fun r => by simpa using ih r (by simpa using h.2 r) (by simpa using h'.2 r)⟩
theorem thin_kems (h : Law.Calls (· matches .kem ..) (B ()) 0) (nb : Law.Calls Svc.bad (B ()) 0) : Law.Calls Prim.kems ((thin G).run B ()) 0 := by
  have free {γ δ} {p : Prims G γ} (a : Only (fun x => Prim.kems x = false) p) {f : γ → Prims G δ} (u : ∀ y, Law.Calls Prim.kems (f y) 0) : Law.Calls Prim.kems (p >>= f) 0 := by
    induction p with
    | ret y => exact u y
    | draw q k ih => exact fun b _ => ih b (a b)
    | ask x k ih => exact ⟨by simp [a.1], fun r => by rw [Nat.zero_sub]; exact ih r (a.2 r)⟩
  have all (p : Served G Bool) : ∀ s, Law.Calls (fun x => (x matches .kem ..) || x.bad) p 0 → (∀ (x : Svc G) s, ¬ ((x matches .kem ..) || x.bad) → Only (fun x => Prim.kems x = false) (thinning x s)) →
      Law.Calls Prim.kems (p.serve thinning s >>= fun r => pure r.1) 0 := by
    induction p with
    | ret => intros; trivial
    | draw q k ih => exact fun s c o b m => ih b s (c b m) o
    | ask x k ih =>
      intro s c o
      show Law.Calls _ ((thinning x s >>= _) >>= _) 0
      rw [LawfulMonad.bind_assoc]
      exact free (o x s (by simpa using c.1)) fun r => ih r.1 r.2 (by simpa using c.2 r.1) o
  rw [Halves.thin_run]
  refine fun k₀ _ => all _ _ (none_of_two h nb) fun x s o => ?_
  cases x with
  | ora | ask | more | side => exact ⟨rfl, fun _ => trivial⟩
  | key | hedge => trivial
  | kem _ x => exact absurd rfl o
  | wish i x =>
    have hi : i ∉ G.corrupt := by simpa [Svc.bad] using o
    have use (k₀ : Keys G) (i : Party G) (j y R u) (hi : i ∉ G.corrupt := by exact hi) : Only (fun x => Prim.kems x = false) (locking k₀ i j y R u) := by
      have e (w) : Prim.kems (.half j i w) = false := decide_eq_false hi
      unfold locking; split_ifs
      · cases y <;> rcases u with (_ | _ | _ | _) | ⟨⟨⟩⟩ <;> first | exact ⟨rfl, fun _ => trivial⟩ | exact ⟨rfl, fun _ => ⟨e _, fun _ => ⟨rfl, fun _ => trivial⟩⟩⟩
      · exact ⟨rfl, fun _ => trivial⟩
    refine Only.map _ ?_
    rcases x with ⟨κ, x⟩ | _ | _ | _ | _ | _ | _
    rotate_left
    · exact ⟨rfl, fun _ => trivial⟩
    · exact ⟨rfl, fun _ => trivial⟩
    · exact (use _ i _ _ _ _).bind fun _ => ⟨rfl, fun _ => (use _ i _ _ _ _).bind fun _ => trivial⟩
    · exact ⟨rfl, fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ => trivial⟩⟩⟩
    · exact ⟨rfl, fun _ => trivial⟩
    · exact ⟨rfl, fun _ => trivial⟩
    cases x with
    | ora | hash | pub | nonce | seeds => exact ⟨rfl, fun _ => trivial⟩
    | runKey | tag => exact use _ i _ _ _ _
    | check | expects => exact (use _ i _ _ _ _).map _
    | due v => exact (Halves.only_mapM _ fun j _ => use s.1 i j (κ j) κ.new (.inl (.mark .view j i v))).map _
    | deposit _ v => exact (Halves.only_mapM _ fun j _ => (use s.1 i j (κ j) κ.new (.inl (.pad v (pairOf i j)))).map _).map _
    | padded v | verdict v => exact ((Halves.only_mapM _ fun j _ => (use s.1 i j (κ j) κ.new (.inl (.pad v (pairOf i j)))).map _).map _).map _
    | close l v S last m =>
      refine (Halves.only_mapM _ fun j _ => use s.1 i j (κ j) κ.new (.inl (.mark l i j v))).bind fun _ =>
        (Halves.only_mapM _ fun j _ => use s.1 i j (κ j) κ.new (.inl (.mark l j i v))).bind fun _ => ?_
      cases last
      · exact ⟨rfl, fun _ => trivial⟩
      · exact (Halves.only_mapM _ fun _ _ => by exact ⟨rfl, fun _ => trivial⟩).bind fun _ => ⟨rfl, fun _ => trivial⟩

/-! ## Through the layer that opens, and the layer that tells -/
variable {C : View G → Prims G Bool} {v : Gains}
theorem opener_gains {e f} (hv : v.Bounds Prim.marked C) (he : ∀ y, Law.Calls Prim.evals (C y) e) (hf : ∀ y, Law.Calls Prim.halves (C y) f) :
    (v.under id (f + 3 * e + 0 * 0)).Bounds Prim.marked ((opener K G).run C) := by
  refine (tools.passes _ _ _ _ _ _ _ _ (opener K G) Prim.marked Prim.marked id fun x s u => ?_).1 ⟨(0, false)⟩ C v _
    (own_of_cost (opener K G) Prim.marked _ (fun x => x.halves.toNat + 3 * x.evals.toNat) (fun _ => false) (fun _ => ⟨fun _ _ => trivial⟩) (fun x s o _ => upto_alone ?_)
      (fun _ _ => .ret _) C _ (fun y => weighs_of (bad := fun _ => false) (c₃ := fun _ => false) (fun x _ => by simp) _ _ _ _ (hf y) (he y)
        (Sessions.calls_none _) (Sessions.calls_none _)) fun _ => Sessions.calls_none _) hv
  · cases x with
    | ora z => exact ⟨.ask (.inl (.ora z)) .ret, rfl, fun k => And.intro rfl ⟨le_rfl, fun _ => trivial⟩⟩
    | ask x => exact ⟨.ask (.inl (.ask x)) .ret, rfl, fun k => And.intro rfl ⟨le_rfl, fun _ => trivial⟩⟩
    | more x => exact ⟨.ask (.inl (.more x)) .ret, rfl, fun k => And.intro rfl ⟨le_rfl, fun _ => trivial⟩⟩
    | _ => cases u
  · rcases x with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨_ | h, u, _⟩
    case half => exact .map _ (one_call _ le_rfl)
    case eval.some => exact (one_call _ le_rfl (n := 1)).bind (m := 2) fun _ => (one_call _ le_rfl (n := 1)).bind (m := 1) fun _ => .map _ (by rcases u with (_ | _ | _ | _) | ⟨⟨⟩⟩ <;> exact one_call _ le_rfl)
    all_goals first | exact absurd rfl o | exact .ask _ _ (Nat.zero_le _)
theorem opener_draws {n} (h : ∀ y, Law.Calls Prim.draws (C y) n) : Law.Calls Prim.draws ((opener K G).run C ()) (1 * n) := by
  refine run_calls (opener K G) (fun _ _ _ => trivial) (fun x s => pay_alone ?_) (fun _ _ => .ret trivial) h ()
  rcases x with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨_ | h, u, _⟩
  case eval.some => rcases u with (_ | _ | _ | _) | ⟨⟨⟩⟩ <;> exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩
  all_goals exact ⟨le_rfl, fun _ => trivial⟩
theorem learner_gains [Data] {f} (hv : v.Bounds Prim.marked C) (hf : ∀ y, Law.Calls Prim.halves (C y) f) (y) :
    (v.under id (f + 0 * 0 + 0 * 0)).Bounds Prim.marked' ((learner G).run fun _ => C y) :=
  (fed_passes (L := learner G) (f := fun (_ : Unit) _ => y) (B := C) (o := Prim.marked) (o' := Prim.marked') (c := id) (fun x s u => by
    obtain ⟨y, f, e, w, k⟩ := telling_one x s
    refine ⟨.ask (.inl y) fun r => .ret (f r).1, ?_, fun _ => And.intro ?_ ⟨le_rfl, fun _ => trivial⟩⟩
    · show alone (learning x s) = _
      rw [e]; exact congrArg (Prog.ask _) (funext fun r => congrArg Prog.ret (Prod.ext rfl (k u r)))
    · rcases w with rfl | w
      · cases y <;> first | rfl | cases u
      · cases y <;> first | rfl | cases w.1) ⟨[]⟩ fun _ =>
    own_of_cost (learner G) Prim.marked _ (fun x => x.halves.toNat) (fun _ => false) (fun _ => .ret _) (fun x s o _ => upto_alone (by
      obtain ⟨y, f, e, w, -⟩ := telling_one x s
      rw [e]; rcases w with rfl | w
      · exact .ask _ _ (by cases y <;> first | exact le_rfl | exact absurd rfl o)
      · exact absurd w.2 o)) (fun _ _ => .ret _) _ _
      (fun _ => weighs_of (c₁ := Prim.halves) (bad := fun _ => false) (fun x _ => by simp) _ _ _ _ (hf y) (Sessions.calls_none _) (Sessions.calls_none _) (Sessions.calls_none _))
      fun _ => Sessions.calls_none _).1 hv
theorem learner_evals [Data] {p : Prims G Bool} {n} (h : Law.Calls Prim.evals p n) : Law.Calls Prim.evals ((learner G).run (fun _ => p) ()) (1 * n) := by
  refine run_calls (learner G) (fun _ => .ret trivial) (fun x s => pay_alone ?_) (fun _ _ => .ret trivial) (fun _ => h) ()
  obtain ⟨y, f, e, w, -⟩ := telling_one x s
  rw [e]
  refine .ask _ _ ?_ fun _ => trivial
  rcases w with rfl | w
  exacts [(Nat.mul_one _).ge, by cases y <;> first | exact Nat.zero_le _ | cases w.1]

/-! ## The claims -/
theorem passing : Passing := fun G K W α fin A M S v hG ⟨hM, hS⟩ hv hb => by
  have t := served_tame (fin := fin) hG hM
  refine ⟨fun y => ⟨undress_gains hM hv y, undress_sends hM y⟩, fun y => ⟨served_kems y, tame_bad (t y), served_sends hG hS y⟩,
    spent G M 3 1, spent G M 3 1 + (spent G M 3 1 + 3 * spent G M 1 0 + 0 * 0), spent G M 3 1 + (spent G M 3 1 + 0 * 0 + 0 * 0), spent G M 1 0, spent G M 3 1,
    ?_, ?_, ?_, ?_, ?_⟩
  iterate 3 simp only [spent, own]; nlinarith [Nat.zero_le (G.n * M), Nat.zero_le G.n]
  · simp only [spent, secrets]; nlinarith [Nat.zero_le (G.n * M), Nat.zero_le G.n, Nat.zero_le (G.n ^ 2 * M), Nat.zero_le (G.n ^ 2)]
  intro C
  have p := fed_passes (L := thin G) (f := fun (y : View G) _ => y) (B := served K fin A) (v := v)
    (thin_profile Prim.marked (fun _ => rfl) (fun _ => rfl) fun _ => rfl) ⟨((0, 0), [])⟩ fun y =>
      busy (t y) Prim.marked ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have g := p.1 ((served_passes hG hM v).1 hv)
  have ev (y) : Law.Calls Prim.evals (C y) _ := thin_evals (t y)
  have ha (y) : Law.Calls Prim.halves (C y) _ := thin_halves (t y)
  have es : spent G M 1 0 ≤ secrets G M := by
    simp only [spent, secrets]; nlinarith [Nat.zero_le (G.n * M), Nat.zero_le G.n, Nat.zero_le (G.n ^ 2 * M), Nat.zero_le (G.n ^ 2)]
  refine ⟨⟨fun y => thin_sends (t y) (served_sends hG hS y), ev, ha, fun y => thin_kems (served_kems y) (tame_bad (t y)), fun y => ?_⟩, g, p.2 ((served_passes hG hM v).2 hb),
    under_under v _ _ ▸ opener_gains g ev ha, Law.calls_mono (opener_draws fun y => thin_draws (t y)) ?_,
    fun D y => ⟨under_under v _ _ ▸ learner_gains g ha y, Law.calls_mono (learner_evals (ev y)) (by omega)⟩⟩
  · show ChosenMoves.Safe ((thin G).run _ ()) [] []
    rw [Halves.thin_run]
    exact fun k₀ _ => safe k₀ _ [] [] [] [] (tame_bad (t y)) (served_owned hG y) nofun
  · simp only [secrets]; nlinarith [Nat.zero_le (G.n * M), Nat.zero_le G.n, Nat.zero_le (G.n ^ 2 * M), Nat.zero_le (G.n ^ 2)]
theorem booksPass : BooksPass := fun _ _ _ _ _ _ _ _ hG hv hM => ⟨books_gains hG hv hM, books_blind hG hM⟩
end MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem
