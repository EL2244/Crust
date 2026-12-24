import Glaze.Game.Quantum.Proof.Pool.TiedCalls
import Glaze.Game.Quantum.Proof.Pool.TiedLazy
/-! # From single moves to the whole run -/
noncomputable section
namespace Glaze.Game.Quantum.Pool
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open _root_.Quantum hiding mean mean_bind mean_map mean_mono mean_const mean_le mean_add mean_mul serve_map
open _root_.Quantum.Extract (Call lift)
open Finset hiding image
open Hybrid (Mid KeyOp SecOp TossOp PadOp CoinOp Rest Up CoinSt Seat upper coinLayer calling)
open Hybrid.Lay (Host Cp)
open scoped ENNReal
variable {Γ : Setting} {α β Z Q τ : Type} {V : Z → Type} {R : Q → Type}
variable {g : Fix V Γ} {C : Finset (Party Γ.ρ)} {K : Party Γ.ρ → Party Γ.ρ → B32} {k : Public} {D : Store (Cell₂ Γ) (Label Γ × Dig) Dig τ} {Qa Qs Qr : ℕ}
section Logs
variable {w w' : Log (scheme₂ Γ)} (a : Agree w w') (M : Model (scheme₂ Γ))
include a
theorem Agree.honest : M.Honest w' = M.Honest w := by funext h c; simp only [Model.Honest, Log.Party, a.corrupt, a.noted]
theorem Agree.enough : M.Enough w' = M.Enough w := by funext h p; simp only [Model.Enough, a.honest]
theorem Agree.agreed : M.Agreed w' = M.Agreed w := by funext s h n; simp only [Model.Agreed, a.enough, Log.Party, a.started]
theorem Agree.reach {s h₀ h} (l : M.Reach w s h₀ h) : M.Reach w' s h₀ h := by
  induction l with
  | first => exact .first
  | next _ x ih => exact .next ih ((a.agreed M).symm ▸ x)
theorem Agree.line {s h₀ h} (l : M.Line w s h₀ h) : M.Line w' s h₀ h := by
  induction l with
  | first => exact .first
  | next _ x c b ih => exact .next ih ((a.agreed M).symm ▸ x) c (by simpa only [Log.Party, a.started, a.noted] using b)
theorem Agree.protects {s h} (e : M.Protects w s h) : M.Protects w' s h := by
  refine ⟨by simpa only [Log.Born, Log.Party, a.pub, a.started, a.noted] using e.1, fun h' r => ?_⟩
  simpa only [Model.Fit, a.honest] using e.2 h' (a.symm.reach M r)
theorem Agree.new {f} (e : M.New w w.Approved false 0 f) : M.New w' w'.Approved false 0 f := fun h l t => e h (a.symm.line M l) (by
  simpa only [Model.Trivial, Log.Approved, Log.Party, a.started, Matrix.cons_val_zero] using t)
end Logs
/-- The verdict, where the hash is a fixed function. -/
theorem law_verdict (H : Bytes → Out) (f : Forgery (types Γ)) : ∃ v : Prop, ∀ (σ : Type) (h : Host (Mid Γ ⊕ Bytes) (Two Mid.Ans fun _ => Out) σ) s
    (M : Model (scheme₂ Γ)) c, (∀ y, lawWith h (Hybrid.hash y) s = .pure (H y, s)) → lawWith h ((M.unapproved 0 f c).via Hybrid.oracles) s =
      .pure ((v ∧ M.Protects c.log (strictAt 0) f.origin) ∧ M.New c.log c.log.Approved false 0 f, s) :=
  ⟨_, fun σ h s M c e => by
    show lawWith _ (Prog.via _ ((accepts (fun x => call (R := Hashes₂ Γ) (.inl x)) 55 _ _ _ >>= fun a => pure (a ∧ _)) >>= fun b => pure (b ∧ _))) s = _
    simp only [accepts, verify, recompute, digest, via_bind, via_call, via_pure, Hybrid.oracles, lawWith_seq, e, PMF.pure_bind, lawWith_pure]
    rfl⟩
theorem stepped_corrupt (j) : Stepped g C K k D Qa Qs Qr (.corrupt j) := fun w c s d a => by
  rw [show clerking (V := V) C (.inl (.corrupt j)) c = (·, c) <$> outside (.corrupt j) from rfl, lawWith_map, law_outside]
  simp only [calling, lawWith_pure, PMF.pure_map]
  exact .pure fun _ => ⟨rfl, rfl, a⟩
theorem knit_start (u : Setup Γ) : Knit g C u.2.2 u.key (world (V := V) C Qa Qs Qr 6 u).start
    { key := u.key, pair l i := ((handed C u).2 l).elim 0 (·.1.2.2.pair i) } (Hall.start C u) where
  log := .refl _
  own := rfl
  owed _ _ _ e := nomatch e
  core := {
    board := rfl, joins := rfl, tr := rfl, tr' := rfl, seats := fun _ _ => .inl ⟨rfl, rfl, rfl, rfl⟩, coins := fun _ => rfl, lam := rfl
    fit := fun _ _ e => (nomatch e), lists := rfl, keys := rfl, key := rfl
    pair := fun l hl i => by simp only [handed, if_pos hl]; rfl
    marks := ⟨fun _ _ e => (nomatch e), fun _ _ e => (nomatch e), fun _ _ e => (e rfl).elim, fun _ _ _ => ⟨fun _ => rfl, fun _ => rfl⟩, fun _ _ _ e => nomatch e⟩
    pages := ⟨fun _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ e => (nomatch e), fun _ _ _ e => (e rfl).elim,
      fun _ _ _ _ e => (nomatch e), fun _ _ _ e => (e rfl).elim⟩
    tossed := fun _ _ _ e => (nomatch e), checked := fun _ _ _ e => nomatch e }
/-- One query, a known value, or one private oracle. -/
def Alone (p : Deep₂ Γ α) : Prop := (∃ c, ∃ e : Dig → α, p = .ask (.hash c) fun y => .ret (e y)) ∨ (∃ v, p = .ret v) ∨
  ∃ z, ∃ e : Mine₂.Ans z → α, p = .ask (.other z) fun r => .ret (e r)
theorem alone_read (s : Lists Γ) (z : Ora₂ Γ) : Alone (s.read z) := by
  have com (h x salt) : Alone (s.commitment h x salt) := by
    unfold Lists.commitment
    dsimp only
    generalize Option.filter _ _ = o
    rcases o with _ | y
    · exact .inl ⟨_, id, rfl⟩
    · simp only [Option.elim_some]; split_ifs
      exacts [.inr (.inl ⟨_, rfl⟩), .inl ⟨_, id, rfl⟩]
  have own (m : Mine₂ Γ) : Alone (mine₂ m) := .inr (.inr ⟨m, id, rfl⟩)
  cases z <;> simp only [Lists.read] <;> first
    | exact com ..
    | (rcases s.written _ with _ | v
       · simp only [Option.elim_none]; split_ifs; exacts [own (.inr _), own (.inl (.inr _))]
       · exact .inr (.inl ⟨v, rfl⟩))
theorem twin_floor (x) {x'} (e : Ground V x = Beneath V x') (s : Hall Γ) (l : lawWith g.host (hall C Qa Qs Qr K k x' s) () = .pure ((cast e (g.floor x), s), ())) :
    Twin (C := Cell₂ Γ) (T := Label Γ × Dig) (Y := Dig) g.host () (under g.host (hall C Qa Qs Qr K k)) (s, ()) (cast e <$> lift (floor x)) (lift (call x')) :=
  .inr ⟨cast e <$> floor x, call x', cast e (g.floor x), (Extract.lift_bind (floor x) fun a => .ret (cast e a)).symm, rfl,
    by rw [lawWith_map, law_floor, PMF.pure_map], by rw [lawWith_call, under, l, PMF.pure_map]⟩
theorem hall_own (z) (s : Hall Γ) : lawWith g.host (hall C Qa Qs Qr K k (.inr z) s) () = .pure ((g.floor (.inr z), s), ()) := by
  rw [hall, lawWith_map]; erw [law_floor]; rw [PMF.pure_map]
theorem hall_move (x) (s : Hall Γ) : lawWith g.host (hall (V := V) C Qa Qs Qr K k (.inl x) s) () =
    (lawWith (topR g C K Qa Qr) (calling C Qa Qs Qr k x s.1) (s.2, ())).map fun r => ((r.1.1, r.1.2, r.2.1), ()) := by
  rw [hall, lawWith_map, law_serve, PMF.map_comp]; rfl
theorem twin_deep {p : Deep₂ Γ α} (a : Alone p) (s : Hall Γ) :
    Twin g.host () (under g.host (hall C Qa Qs Qr K k)) (s, ()) ((kit₂ C).raise (lifted p)) (inside p) := by
  rcases a with ⟨c, e, rfl⟩ | ⟨v, rfl⟩ | ⟨z, e, rfl⟩
  · exact .inl ⟨c, e, rfl, rfl⟩
  · exact .inr ⟨.ret v, .ret v, v, rfl, rfl, rfl, rfl⟩
  · exact (twin_floor (.inr (.inr z)) (x' := .inr (.inr z)) rfl s (hall_own _ s)).map e
/-- Oracle calls have twin routines. -/
theorem twins (x) (c : Clerk Γ) (s : Hall Γ) : ∃ f', Twin g.host () (under g.host (hall C Qa Qs Qr K k)) (s, ()) ((kit₂ C).raise (routine (.inl x) c.toLists)) f' ∧
    clerking C (.inl (.oracle x)) c = (·, c) <$> f' := by
  rcases x with y | z | z
  · exact ⟨_, twin_floor (.inl (.inl y)) (x' := .inl (.oracle (.inl y))) rfl s (by
      rw [hall_move, calling, lawWith_map, Hybrid.oracles, law_hashR, PMF.pure_map, PMF.pure_map]; rfl), rfl⟩
  · cases z
    case mask key ct n => exact ⟨_, twin_deep (p := mine₂ (.inl (.inl (.mask key ct n)))) (.inr (.inr ⟨_, id, rfl⟩)) s, rfl⟩
    all_goals exact ⟨_, twin_floor (.inl (.inr _)) (x' := .inl (.oracle (.inr (.inl _)))) rfl s (by
      rw [hall_move, calling, lawWith_map, Hybrid.oracles, law_midR, upper, lawWith_map, Gives.law (gives_oraR (by simp))]
      simp only [PMF.pure_map]; rfl), rfl⟩
  · exact ⟨_, twin_deep (alone_read _ z) s, rfl⟩
theorem rows_small (row : Γ.ρ ∈ rows) : Γ.ρ.N ≤ 256 := by
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at row
  rcases row with e | e | e | e | e | e | e | e | e | e | e | e <;> rw [e] <;> norm_num
theorem knitted_of (all : Moves fun _ x => ¬ x.isOracle) : Knitted := by
  intro Γ C Qa Qs Qr Z V 𝒜 u q d h M row cnt (g : Fix V Γ)
  show mean (lawWith g.host _ ()) (fun r : Prop × Unit => ind r.1) ≤ mean (lawWith g.host _ ()) fun r : Prop × Unit => ind r.1
  rw [Kit.game_eq, clerkGame, mean_lawWith_seq, mean_lawWith_serve]
  refine staged_le mark₂ (F := (kit₂ C).world C Qa Qs Qr u) (h := g.host) (h' := under g.host (hall C Qa Qs Qr u.2.2 u.key))
    (F' := ⟨Clerk Γ, { key := u.key, pair l i := ((handed C u).2 l).elim 0 (·.1.2.2.pair i) }, clerking C, fun a _ => pure a⟩)
    (Rel := fun w _ c s => Knit g C u.2.2 u.key w c s.1) (fun x w _ c s o a => ?_) (fun x w _ c s d o a => ?_) (fun f w _ c s d a => ?_)
    ((kit₂ C).world_keeps C Qa Qs Qr u) ((kit₂ C).world_fin C Qa Qs Qr u) _ (cnt.1.2 (handed C u)) (knit_start (Qa := Qa) (Qs := Qs) (Qr := Qr) u) (Extract.empty 𝒜.start, ∅)
  · rcases x with (y | _ | _ | _) | z
    · obtain ⟨f', t, e⟩ := twins (g := g) (C := C) (K := u.2.2) (k := u.key) (Qa := Qa) (Qs := Qs) (Qr := Qr) y c s.1
      exact ⟨_, f', t, a.core.lists ▸ Kit.world_oracle .., e⟩
    all_goals first | exact ⟨_, _, twin_floor (.inr (.inl z)) (x' := .inr (.inl z)) rfl s.1 (hall_own _ s.1), rfl, rfl⟩ | cases o
  · rcases x with x | z
    · have := all Γ Z _ V g C u.2.2 u.key (store mark₂ 𝒜.S) Qa Qs Qr x (rows_small row) (store_swaps _) o w c s.1 d a
      simp only [Kit.world]
      rw [lawWith_map, law_serve, PMF.map_comp]
      exact Until.map_left (Bad' := fun r : (_ × Room Γ) × _ => r.1.2.2.2.2.bad) this
    · exact (o rfl).elim
  · obtain ⟨v, e⟩ := law_verdict g.hash f
    simp only [Kit.world]
    rw [mean_lawWith_map, mean_lawWith_serve, lawWith_pure, mean_pure, verdict, mean_lawWith_map, mean_lawWith_serve]
    erw [e _ (topL g C (store mark₂ 𝒜.S) Qa Qr) _ _ _ fun y => law_hashL y w.2 d, e _ (topR g C u.2.2 Qa Qr) _ _ _ fun y => law_hashR y s.1.2]
    rw [mean_pure, mean_pure]
    exact ind_mono fun x => ⟨⟨x.1.1.1, a.log.protects _ x.1.1.2⟩, a.log.new _ x.1.2⟩
end Glaze.Game.Quantum.Pool
