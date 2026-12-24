import RangeKeys.Proof.ShapesRun
import RangeKeys.Proof.ListsQuantum
/-! # The forger for one shape as a layer, and the claims -/
noncomputable section
namespace RangeKeys.Shapes
open Common Common.Hop ShortLived RangeKeys.Lists Classical Finset Function
variable {G : Setting} {Y : Pool G} {sh : Fin G.U → Shape G} {Z : Kinds} {α : Type}

theorem hash_moveOf (n : Notes G) (x : Move Y sh Z) : (moveOf n x).isHash = x.isHash := by cases x <;> rfl
theorem calls_keep (f : Bool → Bool) {p : Prog (Move Y sh Z) Move.Reply α} {k} (h : Law.Calls (fun x => f x.isHash) p k) (n) :
    Law.Calls (fun x => f x.isHash) (Prod.fst <$> p.serve plays n) k := by
  induction p generalizing k n with
  | ret => trivial
  | draw l q ih => exact fun b hb => ih b (h b hb) n
  | ask x q ih =>
    refine ⟨(congrArg (fun b => (f b).toNat) (hash_moveOf n x)).trans_le h.1, fun r => ?_⟩
    simp only [hash_moveOf]; exact ih _ (h.2 _) _
def wrap (Y : Pool G) (sh : Fin G.U → Shape G) (Z : Kinds) : Layer ((Rho × Mat) × (Fin Y.n → G.Γ.PK))
    (Move.Reply (Y := Y) (sh := sh) (Z := Z)) (Lists.Forgery Y) ((Rho × Mat) × (Fin Y.n → G.Γ.PK))
    (Lists.Move.Reply (Y := Y) (X := Z.dealing G)) (Lists.Forgery Y) where
  σ := Notes G
  Z := Empty
  V := Nothing
  ν e := e.elim
  first i := pure (i, 0, 0)
  host x n := .ask (.inl (moveOf n x)) fun r => .ret (replyOf n x r)
  last f _ := pure f
theorem wrap_run (𝒜 : Adversary Y sh Z) : (wrap Y sh Z).run 𝒜 = toLists 𝒜 := by
  funext i
  show Prod.fst <$> ((𝒜 i).serve (wrap Y sh Z).host (0, 0) >>= fun r => pure r.1).serve _ _ = Prod.fst <$> (𝒜 i).serve plays (0, 0)
  generalize ((0, 0) : Notes G) = n
  induction 𝒜 i generalizing n with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b n)
  | ask x k ih => exact congrArg (Prog.ask (moveOf n x)) (funext fun r => ih _ _)
theorem quiet (x : Move Y sh Z) (n : Notes G) (h : ¬ x.isHash = true) : (moveOf n x).isHash.toNat ≤ 0 := by
  rw [hash_moveOf, eq_false_of_ne_true h]; rfl
theorem wrap_own (p : Prog (Move Y sh Z) Move.Reply (Lists.Forgery Y)) (n) :
    (wrap Y sh Z).Mine Move.isHash (onBelow Lists.Move.isHash) p n 0 := by
  induction p generalizing n with
  | ret o => trivial
  | draw l k ih => exact fun b _ => ih b n
  | ask x k ih =>
    rw [Layer.Mine]; split
    · exact fun r => ih r n
    · refine ⟨quiet x n ‹_›, fun r => ?_⟩
      show (wrap Y sh Z).Mine _ _ (k _) _ (0 - _)
      rw [Nat.zero_sub]; exact ih _ _
theorem reduces : Reduces := fun G Y sh Z 𝒜 => by
  refine ⟨simulates 𝒜, fun n m h => ⟨fun i => calls_keep (!·) (h.1 i) _, fun i => RangeKeys.leaves_bind (leaves_serve (h.2 i) _ _) fun _ => id⟩,
    fun k h i => calls_keep id (h i) _, fun v h => ?_⟩
  have := rulesPass _ _ _ _ _ _ _ _ (wrap Y sh Z) Move.isHash Lists.Move.isHash id (fun x n hx =>
    ⟨.ask (.inl (moveOf n x)) fun r => .ret (replyOf n x r).1, (by cases x <;> first | rfl | (cases hx)),
      fun k => ⟨(hash_moveOf n x).trans hx, le_rfl, fun _ => trivial⟩⟩) ⟨(0, 0)⟩ 𝒜 v 0 (fun i => wrap_own (𝒜 i) _) h
  rw [wrap_run] at this
  simpa [Rules.under, Gains.under] using this
theorem unforgeable_of (h : Lists.Unforgeable) (h' : Tight.ListsRules) : Unforgeable := fun G Y sh Z E w hY hX W eS μ fit 𝒜 n m v hA hv =>
  have ⟨a, b, _, d⟩ := reduces G Y sh Z 𝒜
  ⟨a.trans (h G Y _ E w hY hX W eS μ fit _ n m v (b n m hA) (d v hv)),
    fun σ0 s => a.trans (h' G Y _ E w hY hX W σ0 eS μ fit s _ n m v (b n m hA) (d v hv))⟩
theorem atRows_of (h : Lists.AtRows) : AtRows := fun G Y sh Z E w hY hX r hr hU 𝒜 k n m hA hk hc =>
  have ⟨a, b, c, _⟩ := reduces G Y sh Z 𝒜
  a.trans (h G Y _ E w hY hX r hr hU _ k n m (b n m hA) (c k hk) hc)
theorem small_shapes : Hop.Small Move.isHash (Move.Reply (Y := Y) (sh := sh) (Z := Z)) :=
  small_of_kinds [Out, Dig × Cover G, Z.Bits × Op] (by simp only [List.forall_mem_cons]; refine ⟨?_, ?_, ?_, nofun⟩ <;> infer_instance)
    fun x hx => by cases x <;> first | (cases hx; done) | simp
theorem solves : Solves := fun G Y sh Z _ => by
  refine ⟨fun a sk x s hx => ?_, Notes G, (wrap Y sh Z).ν, (wrap Y sh Z).first, (wrap Y sh Z).host, (wrap Y sh Z).last, fun _ => (), ?_⟩
  · cases x with
    | hash y => exact ⟨Full.read (.h y), ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
    | commit e op => exact ⟨Full.read (.g e op), ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
    | draw e σ => exact ⟨Full.read (.draw e σ), ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
    | _ => cases hx
  · have r : Compose.Ready (wrap Y sh Z) Move.isHash Lists.Move.isHash (fun _ => ()) (fun _ => True) routine [] 1 0 1 := by
      refine ⟨(max · 1), fun _ => True, rfl, le_rfl, ⟨fun s x hx => ?_, fun _ x k hx => ?_⟩,
        ⟨fun _ => trivial, fun x n hx _ => ⟨quiet x n hx, fun _ => trivial⟩, fun _ _ _ => trivial⟩, fun _ _ => trivial,
        ⟨fun e => e.elim, fun e => e.elim⟩, small_lists, .inr (.inr ⟨fun _ x hx => ?_, le_rfl⟩)⟩
      · cases x with
        | hash | commit | draw => rfl
        | _ => cases hx
      · exact ⟨(hash_moveOf _ x).trans hx, le_max_left .., fun _ => trivial⟩
      · cases x with
        | hash | commit | draw => exact .inr ⟨.inl _, rfl, rfl, rfl⟩
        | _ => cases hx
    exact (funext wrap_run : (wrap Y sh Z).run = toLists) ▸ r.reduction small_shapes
end RangeKeys.Shapes
