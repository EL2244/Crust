import RangeKeys.Witness.ListsStatement
import RangeKeys.Witness.Fixed
/-! # Proofs of the witness and the controls on lists -/
noncomputable section
namespace RangeKeys.Lists.Control
open Common ShortLived Classical Finset Function Witness
variable {G : Setting} {Y : Pool G} {X : Full.Dealing G} {Q Q' σ α β : Type} {R : Q → Type} {R' : Q' → Type}

theorem met : Lists.Met := by
  intro N U L C pre w hw h1 h2 hC n G
  refine ⟨fun code inj most named => ?_, ?_, fun Y hn => ?_⟩
  · obtain ⟨E, hE⟩ := (Witness.met N U L C pre w hw h1 h2 hC.le).1
    refine ⟨E, hE, hC, fun l pk l' pk' e => ?_⟩
    have e : pre ++ pk.encode ++ code l = pre ++ pk'.encode ++ code l' := e
    rw [List.append_assoc, List.append_assoc, List.append_cancel_left_eq] at e
    have := List.append_inj e (by rw [PK.length_encode, PK.length_encode])
    exact ⟨inj this.2, this.1⟩
  · obtain ⟨c, hc⟩ := exists_injective_nat ((Fin N → Option (Fin n)) × Bytes × Bytes)
    exact ⟨fun l => List.replicate (c l) 0, fun _ _ e => hc (by simpa using congrArg List.length e)⟩
  · refine ⟨(fun i : Fin N => if h : i.val < Y.n then some ⟨i.val, h⟩ else none, [], []), ?_, fun i j x hi hj => ?_⟩
    · have : #{i : Fin N | ¬ i.val < Y.n} ≤ (N - 1) / 3 := by
        have a := card_filter_add_card_filter_not (s := (univ : Finset (Fin N))) fun i => i.val < Y.n
        rw [Fin.card_filter_val_lt, card_univ, Fintype.card_fin] at a; omega
      refine le_trans (card_le_card fun i hi => ?_) this
      exact mem_filter.2 ⟨mem_univ _, by simpa [Listing.bad] using hi⟩
    · dsimp only at hi hj
      split at hi <;> split at hj <;> simp only [Option.some.injEq, reduceCtorEq] at hi hj
      exact Fin.ext (congrArg Fin.val (hi.trans hj.symm) :)

/-! ## Runs that never make a kind of move -/
theorem bind_congr_leaves {P : α → Prop} {p : Prog Q R α} {f g : α → Prog Q R β} (h : Leaves P p) (e : ∀ a, P a → f a = g a) :
    p >>= f = p >>= g := by
  induction p with
  | ret a => exact e a h
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (h b))
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun r => ih r (h r))
theorem serve_never {c : Q → Bool} {I : σ → Prop} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (step : ∀ x s, c x = false → I s → Leaves (fun r => I r.2) (h x s)) {p : Prog Q R α} (hp : p.Calls c 0) {s} (hs : I s) :
    Leaves (fun r => I r.2) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hs
  | draw l k ih => exact fun b => ih b (hp b) hs
  | ask x k ih =>
    have e : c x = false := by simpa using hp.1
    exact RangeKeys.leaves_bind (step x s e hs) fun r hr => ih r.1 (by simpa using hp.2 r.1) hr
/-- A property of states that opening and requests keep, as far as the adversary makes them. -/
theorem host_keeps {c : Move Y X → Bool} {I : State Y → Prop} (a : Rho × Mat)
    (opens : ∀ κ l s, c (.open κ l) = false → I s → I { s with opened := update s.opened κ (some l) })
    (turns : ∀ l κ t s u, c (.turn l κ t) = false → s.opened κ = some l → I s → I (s.after l κ t u))
    (x : Move Y X) (s : State Y) (hx : c x = false) (hs : I s) : Leaves (fun r => I r.2) (host a x s) := by
  cases x with
  | hash | commit | draw => exact RangeKeys.leaves_map _ fun _ => hs
  | «open» κ l => show I (s.begin κ l); unfold State.begin; split; exacts [opens κ l s hx hs, hs]
  | turn l κ t => simp only [host]; split; exacts [RangeKeys.leaves_map _ fun _ => turns l κ t s _ hx ‹_› hs, hs]
  | sign j m => simp only [host]; split; exacts [RangeKeys.leaves_map _ fun _ => hs, hs]
theorem wins_of_empty {a : Rho × Mat} {f : Forgery Y} {s : State Y} (h : s.held a f = ∅) : Wins a f s = (f.sigs ≠ []) := by
  rw [Wins, h, card_empty]; exact propext List.length_pos_iff
theorem held_empty {a : Rho × Mat} {f : Forgery Y} {s : State Y} (h : s.steps f.L = (.empty, ∅)) : s.held a f = ∅ := by
  rw [State.held, filter_eq_empty_iff, h]
  intro x hx
  obtain ⟨-, l, π, r, t, z, -⟩ := mem_filter.1 hx
  cases z.1
theorem termsNeeded : TermsNeeded := by
  intro G Y X drop terms 𝒜 never
  refine congrArg (fun p => (lazy Full.Point.law p (fun _ => none) True).toReal)
    (congrArg (Prog.bind _) (funext fun a => congrArg (Prog.bind _) (funext fun k => ?_)))
  have inv := serve_never (host_keeps (c := Move.opensOn terms)
    (I := fun s : State Y => (∀ κ l, s.opened κ = some l → l.2.2 ≠ terms) ∧ ∀ l : Listing Y, l.2.2 = terms → s.steps l = (.empty, ∅)) a
    (fun κ l s c h => ⟨fun κ' l' e => by
      by_cases q : κ' = κ
      · subst q; obtain rfl : l = l' := by simpa using e
        simpa [Move.opensOn] using c
      · exact h.1 κ' l' (by simpa [q] using e), h.2⟩)
    fun l κ t s u _ o h => ⟨h.1, fun l' e => (update_of_ne (fun x : l' = l => h.1 κ l o (x ▸ e)) ..).trans (h.2 l' e)⟩)
    (never (a, fun j => (k j).1)) (s := .empty) ⟨fun _ _ e => (by cases e), fun _ _ => rfl⟩
  simp only [retermed, serve_map, Common.via_map, bind_map_left]
  refine bind_congr_leaves (leaves_via inv _) fun y hy => ?_
  have e : passes a (fun j => (k j).1) { y.1 with L := (y.1.L.1, y.1.L.2.1, terms) } = passes a (fun j => (k j).1) y.1 := by
    simp only [passes, drop y.1.L.1 y.1.L.2.1 terms y.1.L.2.2]; rfl
  rw [e]
  exact congrArg (Prog.bind _) (funext fun ok => congrArg (fun z => pure (ok ∧ z))
    (wins_of_empty (f := { y.1 with L := (y.1.L.1, y.1.L.2.1, terms) }) (held_empty (hy.2 _ rfl))))
theorem echoesAlone : EchoesAlone := by
  intro G Y X
  refine ⟨fun 𝒜 never => ?_, fun a f κ t hL hN ⟨π⟩ e => ?_⟩
  · refine congrArg (fun p => (lazy Full.Point.law p (fun _ => none) True).toReal)
      (congrArg (Prog.bind _) (funext fun a => congrArg (Prog.bind _) (funext fun k => ?_)))
    have inv := serve_never (host_keeps (c := Move.releases) (I := fun s : State Y => s.passed = ∅) a (fun _ _ _ _ h => h)
      fun l κ t s u c _ h => by
        refine Set.union_empty_iff.2 ⟨h, Set.eq_empty_of_forall_notMem fun x z => ?_⟩
        rcases t with ⟨j, y⟩ | _ | _ | _
        · cases y <;> first | exact z.2 | cases c
        all_goals exact z.2)
      (never (a, fun j => (k j).1)) (s := .empty) rfl
    refine bind_congr_leaves (leaves_via inv _) fun y hy => ?_
    exact congrArg (Prog.bind _) (funext fun ok => congrArg (fun z => pure (ok ∧ z))
      (wins_of_empty (by rw [State.held, hy]; simp)))
  · let r : Request f.L.on := ⟨f.msg, [], 0⟩
    let p : Process f.L.on := ⟨fun _ => none, none, some π, some t, fun _ => some r, fun _ => none⟩
    refine ⟨⟨fun _ => none, update (fun _ => (.empty, ∅)) f.L (⟨fun _ _ => False, fun _ _ => p, []⟩, ∅), ∅⟩, ?_, by simp [State.held]⟩
    simp only [update_self]
    refine mem_filter.2 ⟨mem_product.2 ⟨mem_univ _, mem_range.2 hL⟩, ⟨0, hN⟩, π, r, t, ⟨rfl, rfl, ?_⟩, rfl, rfl, by rw [e]⟩
    refine (Nat.sub_le _ _).trans ?_
    have := card_le_card (s := (univ : Finset (Party G))) (t := f.L.badᶜ ∪ f.L.bad) fun j _ => by
      by_cases q : j ∈ f.L.bad <;> simp [q]
    rw [card_univ, Fintype.card_fin] at this
    refine (this.trans (card_union_le _ _)).trans (Nat.add_le_add_right (card_le_card fun j hj => ?_) _)
    exact mem_filter.2 ⟨mem_univ _, mem_compl.1 hj, rfl, r, rfl, rfl, rfl⟩

/-- The adversary that names a list with no honest place and the key 0. -/
def outsider (who : Fin G.D ↪ Party G) (σ : G.Γ.Sig) : Adversary Y X := fun i => do
  let pk : PK := ⟨i.1.1, i.1.2, 0⟩
  let mu ← digest (fun x => (call (Move.hash x) : Prog (Move Y X) Move.Reply Out)) pk []
  let o : Out ← call (Move.hash (mu ++ w1Encode 0))
  pure ⟨(fun _ => none, [], []), pk, who, fun _ => σ, [], [⟨take 48 o, 0, 0⟩]⟩
theorem sure_of_at {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {p : Prog Z V Prop} (h : ∀ g, At g id p) :
    (lazy ν p (fun _ => none) True).toReal = 1 := by
  have h1 : ∀ x ∈ (lazy ν p fun _ => none).support, x = True := fun x hx => by
    obtain ⟨g, -, h2⟩ := exists_fixed _ _ _ hx
    exact eq_true (h g x h2)
  have h2 : lazy ν p (fun _ => none) True = 1 :=
    (PMF.apply_eq_one_iff _ _).2 (Set.Subset.antisymm (fun x hx => h1 x hx) fun x hx => by
      obtain ⟨y, hy⟩ := PMF.support_nonempty (lazy ν p fun _ => none)
      rw [Set.mem_singleton_iff.1 hx, ← h1 y hy]; exact hy)
  rw [h2]; rfl
theorem unsound : Unsound := by
  intro G Y X hN ⟨σ⟩
  let who : Fin G.D ↪ Party G := Fin.castLEEmb (by unfold Setting.D Setting.f; omega)
  refine ⟨fun _ => rfl, outsider who σ, ⟨fun i => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩, fun i _ _ _ => le_rfl⟩,
    fun i => ⟨(by decide : 1 ≤ 3), fun _ => ⟨(by decide : 1 ≤ 2), fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩, sure_of_at _ fun g => ?_⟩
  refine At.any _ fun a => At.any _ fun k => ?_
  let H (x : Bytes) : Out := g (.h x)
  let pk : PK := ⟨a.1, a.2, 0⟩
  let ct := take 48 (H (take 64 (H (take 64 (H pk.encode) ++ [])) ++ w1Encode 0))
  refine At.bind (P := (· = (⟨(fun _ => none, [], []), pk, who, fun _ => σ, [], [⟨ct, 0, 0⟩]⟩, .empty))) (At.of_eq rfl rfl) ?_
  rintro _ rfl
  refine At.bind (P := id) ?_ fun ok h => At.pure ⟨h, (wins_of_empty (held_empty rfl)).mpr (List.cons_ne_nil _ _)⟩
  intro x hx
  rw [onH, fixed_via g (u := H) fun _ => rfl, trusting] at hx
  simp only [Option.elim_none, each_pure, pure_bind] at hx
  refine At.of_eq (g := H) (P := id) (a := _) rfl ?_ x hx
  refine ⟨fun _ => trivial, fun _ => rfl, List.nodup_singleton _, fun b hb => ?_⟩
  rw [List.mem_singleton.1 hb]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [size_lt_iff (by norm_num)]; intro i; simp [centred]
  · exact congrArg (fun w => take 48 (H (_ ++ w1Encode w))) (w1At_zero a ct (H ct)).symm
  · simp [weight]
end RangeKeys.Lists.Control
