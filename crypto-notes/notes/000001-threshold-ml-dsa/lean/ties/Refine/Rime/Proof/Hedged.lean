import Refine.Rime.Statement.Hedged
import Refine.Rime.Proof.Named
import Refine.Rime.Proof.Served
/-! # A hedged Commit is a Commit on the hashed salt -/
noncomputable section
namespace Rime.Tie.Hedged
variable [Form]
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000
open Classical Function MeasureTheory Aeneas Aeneas.Std Result Rust rime Rime.Encoding Common.Hop Named
open Common hiding fixed
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {α β : Type}

/-- Each process holds the seed of its party. -/
def Seeded (s : State φ κ) : Prop := ∀ y ∈ s.processes, key y.1.seed = s.seed y.2.1
section
variable [X : rime.Ext] {O : Oracles φ κ} {D : Description (G φ κ) → Slice U8} {L : Description (G φ κ) → Links φ κ}
  {vk : Model.Keys ρ (φ.world κ)} {s s' : State φ κ} {f : Front φ κ} {m : Model.State ρ (φ.world κ)} {r : Option Bytes} {c₁ : Key} {c₂ : Seed}
theorem serve_seed {y} (h1 : ∀ p, y ≠ .name p) (h2 : ∀ i b, y ≠ .recover i b) (e : Tie.serve O c₁ c₂ y s = ok (r, s')) :
    s'.processes = s.processes ∧ s'.seed = s.seed := by
  cases y <;> try first | exact (h1 _ rfl).elim | exact (h2 _ _ rfl).elim
  all_goals
    refine Ends.at (P := fun z : _ × State φ κ => z.2.processes = s.processes ∧ z.2.seed = s.seed) ?_ e
    simp only [Tie.serve]
    repeat' first
      | with_reducible apply Named.ends_bind | with_reducible apply ends_elim | with_reducible exact ends_fail
      | (with_reducible apply ends_ok; exact ⟨rfl, rfl⟩)
      | split | intro _ | exact ends_ok ⟨rfl, rfl⟩
theorem stays (M : Meets O D L) (h : Sim O L ∅ vk s f m) (z : Seeded s) {y} (e : Tie.serve O c₁ c₂ y s = ok (r, s')) : Seeded s' := by
  by_cases h1 : ∃ p, y = .name p
  · obtain ⟨p, rfl⟩ := h1
    rw [← (Prod.mk.inj (Result.ok_injective e)).2]; split <;> exact z
  by_cases h2 : ∃ i b, y = .recover i b
  swap
  · obtain ⟨a, b⟩ := serve_seed (fun p a => h1 ⟨p, a⟩) (fun i b a => h2 ⟨i, b, a⟩) e
    rw [Seeded, a, b]; exact z
  obtain ⟨i, b, rfl⟩ := h2
  cases hp : m.description with
  | none => simp only [Tie.serve, h.desc, hp, Option.elim_none] at e; cases Result.ok_injective e; exact z
  | some p =>
    obtain ⟨d, K, -⟩ := M p (h.names p hp).1
    obtain ⟨u, eu, -, -, h2⟩ := WP.spec_imp_exists (K.recover (arr 32#usize (s.seed i)) b)
    simp only [Tie.serve, elim_eq (h.desc.trans hp), d, bind_tc_ok, eu] at e
    split at e
    · cases Result.ok_injective e; exact z
    rename_i hi
    rcases u with x | a
    swap; · cases Result.ok_injective e; exact z
    cases hy : decode (IsRecord p (bytes b.val)) with
    | none => simp only [hy, Option.bind_none, Option.elim_none] at e; exact (not_fail e).elim
    | some y =>
      have h3 := (h2 y (decode_some hy)).2 i (h.lists hp hi (Finset.notMem_empty _))
      have hx : key x.seed = s.seed i := by
        cases ho : run O () (recover p (key (arr 32#usize (s.seed i))) i y) with
        | none => rw [ho] at h3; obtain ⟨_, a, -⟩ := h3; cases a
        | some v => rw [ho] at h3; obtain ⟨_, a, -, h4⟩ := h3; cases a; exact (K.keeps _ _ h4).trans (key_arr _)
      cases hg : run O () (check p y) with
      | none => simp only [hy, Option.bind_some, hg, Option.elim_none] at e; exact (not_fail e).elim
      | some g =>
        simp only [hy, Option.bind_some, hg, Option.elim_some] at e
        cases Result.ok_injective e
        intro y a
        rcases List.mem_append.1 a with a | a
        exacts [z y a, by rw [List.mem_singleton.1 a]; exact hx]
end

/-! ## The front -/
def commits : (face φ κ).O ⊕ Model.Move ρ (φ.world κ) → Bool | .inr (.request _ (.commit ..)) => true | _ => false
theorem no_commit (x : Key) : ∀ (p : Tie.Below φ κ α) m, p.Calls commits 0 →
    (p.via (beside x)).serve (Hedge.host (wire φ κ)) m = p.serve (Model.host tests (face φ κ)) m
  | .ret _, _, _ => rfl
  | .draw _ k, m, c => congrArg (Prog.draw _) (funext fun b => no_commit x (k b) m (c b))
  | .ask (.inl o) k, m, c => congrArg (Prog.bind _) (funext fun r => no_commit x (k r.1) r.2 (c.2 _))
  | .ask (.inr y) k, m, c => by
    have e : Hedge.host (wire φ κ) (.inr (y, x)) m = Model.host tests (face φ κ) (.inr y) m := by
      rcases y with _ | _ | _ | _ | _ | ⟨n, _ | _ | _ | _⟩ <;> first | rfl | exact absurd c.1 (by simp [commits])
    have z : commits (.inr y : (face φ κ).O ⊕ _) = false := by have := c.1; cases h : commits (.inr y) <;> simp_all
    exact (congrArg (Prog.bind · _) e).trans (congrArg (Prog.bind _) (funext fun r => no_commit x (k r.1) r.2 (by simpa using c.2 r.1)))
theorem front_plain (vk) {y : Call φ κ} (h : ∀ n b, y ≠ .commit n b) (f : Front φ κ) : (Tie.front vk (.inr y) f).Calls commits 0 := by
  cases y <;> (try exact (h _ _ rfl).elim) <;> simp only [Tie.front, Option.elim] <;> repeat' split
  all_goals first
    | exact trivial
    | exact ⟨le_rfl, fun _ => trivial⟩
    | exact ⟨le_rfl, fun | none => trivial | some _ => ⟨le_rfl, fun _ => trivial⟩⟩
theorem handle_of {b b' : Slice U8} {y : Bytes} (l : 64 ≤ b.length) (e : bytes b'.val = (bytes b.val).take 64 ++ y) : handle b' = handle b := by
  rw [handle, handle, fixed, fixed, e, fix_append_left _ _ (by simpa using l), fix_of_take _ le_rfl]
section
variable [X : rime.Ext] {D : Description (G φ κ) → Slice U8} {L : Description (G φ κ) → Links φ κ} (g : Tables φ κ)
  {vk : Model.Keys ρ (φ.world κ)} {s : State φ κ} {f : Front φ κ} {m : Model.State ρ (φ.world κ)}
/-- Each call of the game with the hedge is a call of the game with none, for the code and for the model alike. -/
theorem step (M : Meets g.oracles D L) (h : Sim g.oracles L ∅ vk s f m) (z : Seeded s) (y : Call φ κ) (x : Key) : ∃ y',
    (∀ c₁ c₂, serve g.oracles c₁ c₂ (y, x) s = Tie.serve g.oracles c₁ c₂ y' s) ∧
    Common.fixed g ((front vk (.inr (y, x)) f).serve (Hedge.host (wire φ κ)) m) =
      Common.fixed g ((Tie.front vk (.inr y') f).serve (Model.host tests (face φ κ)) m) := by
  by_cases hy : ∀ n b, y ≠ .commit n b
  · refine ⟨y, fun _ _ => ?_, congrArg _ (no_commit x _ m (front_plain vk hy f))⟩
    cases y <;> first | rfl | exact (hy _ _ rfl).elim
  simp only [not_forall, not_not] at hy
  obtain ⟨n, b, rfl⟩ := hy
  have idle (b') (e : handle b' = handle b) (l : b'.length ≠ 96 ∨ f.dropped n 0 (handle b)) (t : b.length ≠ 96 ∨ f.dropped n 0 (handle b)) :
      Common.fixed g ((front vk (.inr (.commit n b, x)) f).serve (Hedge.host (wire φ κ)) m) =
        Common.fixed g ((Tie.front vk (.inr (.commit n b')) f).serve (Model.host tests (face φ κ)) m) := by
    simp only [front, Tie.front, e, if_pos l, if_pos t]; rfl
  obtain ⟨e1, e2, -⟩ | ⟨p, G', a, d, e1, e2, -, hp, S⟩ := h.process M n
  · refine ⟨.commit n b, fun _ _ => by simp only [serve, Tie.serve, e1, Option.elim_none], ?_⟩
    by_cases t : b.length ≠ 96 ∨ f.dropped n 0 (handle b)
    · exact idle b rfl t t
    · simp only [front, Tie.front, if_neg t]
      show Common.fixed g (Prog.bind (Hedge.host _ _ m) _) = Common.fixed g (Prog.bind (Model.host tests (face φ κ) (.inr _) m) _)
      simp only [Hedge.host, Model.host, Model.answer, e2]; rfl
  let salt := Hedge.salted (wire φ κ) (g (.inr (.o (Hedge.input (m.seed a.i) (fixed 32 (b.val.drop 64)) x))))
  have live (b' : Slice U8) (e : bytes b'.val = (bytes b.val).take 64 ++ salt.bytes) (t : ¬ (b.length ≠ 96 ∨ f.dropped n 0 (handle b))) :
      Common.fixed g ((front vk (.inr (.commit n b, x)) f).serve (Hedge.host (wire φ κ)) m) =
        Common.fixed g ((Tie.front vk (.inr (.commit n b')) f).serve (Model.host tests (face φ κ)) m) := by
    have l : b.val.length = 96 := not_not.1 (not_or.1 t).1
    have e₁ := handle_of (show 64 ≤ b.val.length by omega) e
    have l' : b'.val.length = 96 := by have := congrArg List.length e; simp [l] at this; exact this
    have e₂ : fixed 32 (b'.val.drop 64) = salt := by rw [fixed, bytes_drop, e, List.drop_left' (by simp [l]), fix_B]
    have t' : ¬ (b'.length ≠ 96 ∨ f.dropped n 0 (handle b)) := fun u => t (u.imp (fun a => (a l').elim) id)
    simp only [front, Tie.front]
    generalize fixed 32 (b'.val.drop 64) = v at e₂
    generalize handle b' = u at e₁
    subst e₁ e₂
    rw [if_neg t, if_neg t']
    show Common.fixed g (Prog.bind (Hedge.host _ _ m) _) = _
    simp only [Hedge.host, e2, Option.elim_some]; rfl
  cases c : (s.kept n).offered (handle b) with
  | none =>
    by_cases t : b.length ≠ 96 ∨ f.dropped n 0 (handle b)
    · exact ⟨.commit n b, fun _ _ => by simp only [serve, Tie.serve, e1, Option.elim_some, c, Option.elim_none], idle b rfl t t⟩
    have l : b.val.length = 96 := not_not.1 (not_or.1 t).1
    obtain ⟨b', -, e⟩ := slice_ok ((bytes b.val).take 64 ++ salt.bytes) (by simp [l]; scalar_tac)
    exact ⟨.commit n b', fun _ _ => by
      simp only [serve, Tie.serve, e1, Option.elim_some, c, Option.elim_none, handle_of (show 64 ≤ b.val.length by omega) e], live b' e t⟩
  | some o =>
    have := (h.kept n).1 (handle b); rw [c] at this
    obtain ⟨dr, u, hu, ho⟩ := this
    have ho := ho.get hp e2
    obtain ⟨r, er, hr⟩ := WP.spec_imp_exists ((S (m.kept n)).hedged o b (arr 32#usize x))
    split at hr
    · rename_i short
      have l : b.length ≠ 96 := by omega
      refine ⟨.commit n b, fun _ c₂ => ?_, idle b rfl (.inl l) (.inl l)⟩
      have offered : (m.kept n).offered (handle b) = true := by by_contra a; simp [flagged, a] at hu
      obtain ⟨r', e', h1, -⟩ := WP.spec_imp_exists ((S (m.kept n)).commit o _ b (arr 48#usize c₂) ho offered)
      obtain ⟨w, rfl, hw⟩ := h1 l
      obtain ⟨_, rfl, -⟩ := hr
      have nw : why w ≠ .nobody := by rw [hw]; split <;> nofun
      simp only [serve, Tie.serve, e1, Option.elim_some, c, er, e', bind_tc_ok, if_neg nw]
    rename_i long
    have l : 96 ≤ b.val.length := not_lt.1 long
    obtain ⟨m1, m2⟩ := (S (m.kept n)).mine o _ ho
    rw [if_neg (not_or.2 ⟨m1, not_not.2 (Rust.bytes_injective (by
      rw [m2, handle, fixed, bytes_fix _ (by simp; omega), bytes_take]))⟩)] at hr
    obtain ⟨out, rfl, eo⟩ := hr
    have eo : bytes out.deref.val = (bytes b.val).take 64 ++ (salt.bytes ++ (bytes b.val).drop 96) := by
      have k := z _ (List.mem_of_getElem? e1)
      have w : ((bytes b.val).drop 64).take 32 = B.bytes (fixed 32 (b.val.drop 64)) := by rw [fixed, bytes_fix _ (by simp; omega), bytes_drop]
      rw [key_arr, w, show key p.seed = m.seed a.i from k.trans (congrFun h.seed _), List.append_assoc] at eo
      rw [show out.deref.val = out.val by simp [alloc.vec.Vec.deref], eo]; rfl
    refine ⟨.commit n out.deref, fun _ _ => by simp only [serve, e1, Option.elim_some, c, er, bind_tc_ok], ?_⟩
    by_cases l' : b.length = 96
    · refine live _ (by rw [eo, List.drop_of_length_le (by simpa using l'.le), List.append_nil]) (by simp [l', dr])
    · refine idle _ (handle_of (show 64 ≤ b.val.length by omega) eo) (.inl fun a => l' ?_) (.inl l')
      have := congrArg List.length eo
      have a : out.deref.val.length = 96 := a
      show b.val.length = 96
      simp only [Rust.bytes_length, List.length_append, List.length_take, List.length_drop, length_B] at this; omega
end

/-! ## The whole game -/
theorem wins_le (R : Refines) (hρ : ρ ∈ served) (code : Tables φ κ → rime.Ext) (hc : ∀ g, Computes (X := code g) φ g.oracles)
    (k least weak) (hw : Form.mode = .wanted → weak = true) (A : Player φ κ (Model.Output ρ (φ.world κ))) (g : Tables φ κ) (r : ENNReal → ENNReal → Prop) (refl : ∀ x, r x x)
    (sum : ∀ (p : PMF (Fin ρ.n → Key)) (a b : _ → ENNReal), (∀ s, r (a s) (b s)) → r (∑' s, p s * a s) (∑' s, p s * b s))
    (lost : (∀ x, φ.made x) ∨ ∀ x, r 0 x) : r (wins code k least weak A g)
      (Common.fixed g (play (Model.setup.via (face φ κ).text) (Hedge.host (wire φ κ))
        (fun z m => (Model.final k least weak (z, 0) m).via (face φ κ).text) (toModel A)) true) := by
  let X := code g
  obtain ⟨id, ack, -⟩ := @R X φ ρ hρ κ g.oracles (hc g)
  obtain ⟨D, L, M⟩ := meets R hρ (hc g)
  let vk (seed : Fin ρ.n → Key) : Model.Keys ρ (φ.world κ) := fun j => if j ∉ κ.C then some (φ.pub (hk g.oracles (.identity (seed j)))) else none
  have first : Common.fixed g (Model.setup.via (face φ κ).text) = (unif (Fin ρ.n → Key)).map fun seed =>
      (vk seed, ⟨seed, vk seed, none, [], [], fun _ => ⟨fun _ => false, fun _ => none, fun _ => none⟩, []⟩) := by
    have once : Once (Fin ρ.n → Key) (Model.setup (ρ := ρ) (W := φ.world κ)) :=
      once_early once_sample fun _ => noDraw_bind (noDraw_each fun _ => still_ite (calm_H _).still trivial) fun _ => trivial
    rw [law_once g once]
    congr 1; funext seed
    have : (fun j => (value (oracle g.oracles) seed (if j ∉ κ.C then (H (T := T φ κ) (.identity (seed j))).run else pure none)).map
        fun y => φ.pub y) = vk seed := funext fun j => by simp only [vk, value_ite]; split <;> rfl
    simp only [Model.setup, value_bind, value_sample, value_each, value_pure]
    erw [value_sample, this]
  rw [play, show ∀ (p : Prog (face φ κ).Z (face φ κ).V _) (F : _ → Prog (face φ κ).Z (face φ κ).V Bool), p >>= F = p.bind F from
    fun _ _ => rfl, fixed_bind', first, PMF.bind_map, wins, PMF.bind_apply, PMF.bind_apply]
  refine sum _ _ _ fun seed => ?_
  have ids : identities (κ := κ) seed = ok fun j => if j ∈ κ.C then none else
      if φ.made (hk g.oracles (.identity (seed j))) then some (φ.pub (hk g.oracles (.identity (seed j)))) else none :=
    each_ok _ _ fun j => by
      split
      · rfl
      · obtain ⟨r, e, hr⟩ := WP.spec_imp_exists (id (arr 32#usize (seed j)))
        rw [key_arr] at hr; dsimp only at hr
        rw [e, bind_tc_ok]; split at hr
        · obtain ⟨y, rfl, a⟩ := hr; simp only [*, if_true, fixed, fix_B]
        · obtain ⟨y, rfl, -⟩ := hr; simp only [*, if_false, Bool.false_eq_true]
  rw [ids, returned_ok, Option.elim_some]
  split
  · rename_i bad
    obtain all | low := lost
    · obtain ⟨j, hj, e⟩ := bad; simp [hj, all] at e
    · simpa using low _
  rename_i good
  have made (j) (hj : j ∉ κ.C) : φ.made (hk g.oracles (.identity (seed j))) = true := by
    by_contra a; exact good ⟨j, hj, by simp [hj, a]⟩
  rw [show (fun j => if j ∈ κ.C then none else if φ.made (hk g.oracles (.identity (seed j))) then
    some (φ.pub (hk g.oracles (.identity (seed j)))) else none) = vk seed from funext fun j => by
      by_cases hj : j ∈ κ.C <;> simp [vk, hj, made]]
  refine (show ∀ a b, a = b → r a b from fun a _ e => e ▸ refl a) _ _ (congrArg (fun p : PMF Bool => p true) ?_)
  simp only [comp_def, toModel]
  rw [show ∀ (p : Prog (face φ κ).Z (face φ κ).V _) (F : _ → Prog (face φ κ).Z (face φ κ).V Bool), p >>= F = p.bind F from
    fun _ _ => rfl, fixed_bind', show ∀ q : Below φ κ (_ × Front φ κ), Prod.fst <$> q = q.bind fun a => .ret a.1 from fun _ => rfl,
    serve_bind', fixed_bind', nested]
  simp only [law_still g (still_final ..), Prog.serve, Common.fixed, PMF.bind_map, PMF.bind_bind, PMF.pure_bind, comp_def]
  refine lawWith_together (fun s u => Sim g.oracles L ∅ (vk seed) s u.1 u.2 ∧ Seeded s) _ _ (fun z s u h => ?_) (fun x s u h => ?_) _ _ _ ?_
  · simp only [h.1.alive, Bool.false_or, final_same h.1 k least weak (z, 0) hw]
  · cases x with
    | inl o =>
      refine ⟨_, Common.fixed g ((face φ κ).shown o), (·, s), (·, u), rfl, ?_, fun _ => ⟨rfl, h⟩⟩
      show (Common.fixed g (Prog.bind (Prog.bind ((face φ κ).shown o) fun a => .ret (a, u.2)) fun r => .ret ((r.1, u.1), r.2))).map _ = _
      simp only [fixed_bind', Common.fixed, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]; rfl
    | inr y =>
      obtain ⟨y', e₁, e₂⟩ := step g M h.1 h.2 y.1 y.2
      refine ⟨_, unif (Key × Seed), fun τ => (returned (serve g.oracles τ.1 τ.2 y s)).getD (none, { s with crashed := true }),
        fun τ => ((Tie.under g.oracles τ (Tie.front (vk seed) (.inr y') u.1) u.2).1.1,
          (Tie.under g.oracles τ (Tie.front (vk seed) (.inr y') u.1) u.2).1.2, (Tie.under g.oracles τ (Tie.front (vk seed) (.inr y') u.1) u.2).2),
        PMF.monad_map_eq_map _ _, ?_, fun τ => ?_⟩
      · exact (congrArg (PMF.map _) (e₂.trans (front_law u.2 g (vk seed) y' u.1))).trans (PMF.map_comp ..)
      · obtain ⟨s', e, h'⟩ := keeps hρ M ack h.1 τ y' fun _ _ => Finset.notMem_empty _
        have z := stays M h.1 h.2 e
        rw [← e₁] at e
        simp only [show serve g.oracles τ.1 τ.2 y s = _ from e, returned_ok, Option.getD_some]; exact ⟨trivial, h', z⟩
  · exact ⟨⟨rfl, rfl, rfl, rfl, fun j hj => ⟨made j hj, if_pos hj⟩, rfl, rfl, fun _ a => by simp at a, rfl, ⟨rfl, rfl, fun _ _ _ _ a => by simp at a⟩,
      ⟨rfl, rfl, fun _ _ _ _ a => by simp at a⟩,
      fun _ => ⟨fun _ => .inl rfl, fun _ => .inl rfl, fun _ => .inl rfl⟩, fun _ _ => .inl rfl⟩, fun _ a => by simp at a⟩
theorem chance_le (R : Refines) (hρ : ρ ∈ served) (code : Tables φ κ → rime.Ext) (hc : ∀ g, Computes (X := code g) φ g.oracles)
    (k least weak) (hw : Form.mode = .wanted → weak = true) (A : Player φ κ (Model.Output ρ (φ.world κ))) :
    chance code k least weak A ≤ Hedge.chance (wire φ κ) k least weak (toModel A) ∧
      ((∀ x, φ.made x) → chance code k least weak A = Hedge.chance (wire φ κ) k least weak (toModel A)) := by
  have : ∀ z, DiscreteMeasurableSpace ((face φ κ).V z) := fun _ => ⟨fun _ => trivial⟩
  have : ∀ z, Countable ((face φ κ).V z) := fun
    | .inl _ => inferInstanceAs (Countable Wide.Stream) | .inr (.o _) => inferInstanceAs (Countable (B _))
    | .inr (.a _) => inferInstanceAs (Countable Mat)
  have one (p : PMF Bool) : avg p (fun b => if b then 1 else 0) = p true := by simp [avg, tsum_fintype]
  rw [Hedge.chance, chance_on]
  have le := fun g => wins_le R hρ code hc k least weak hw A g (· ≤ ·) le_refl
    (fun _ _ _ h => ENNReal.tsum_le_tsum fun s => mul_le_mul_right (h s) _) (.inr fun _ => zero_le)
  have eq := fun all g => wins_le R hρ code hc k least weak hw A g (· = ·) (fun _ => rfl) (fun _ _ _ h => by simp only [h]) (.inl all)
  generalize play _ _ _ (toModel A) = p at le eq ⊢
  have mean : lazy (face φ κ).ν p (fun _ => none) true = ∫⁻ g, Common.fixed g p true ∂Measure.infinitePi fun z => ((face φ κ).ν z).toMeasure := by
    simp only [← one]; exact drawn _ _ _ _ p _
  have ms : Measurable fun g : Tables φ κ => Common.fixed g p true := by simp only [← one]; exact measurable_fixed p _
  have up : (⨅ (u : Tables φ κ → ENNReal) (_ : Measurable u) (_ : wins code k least weak A ≤ u),
      ∫⁻ g, u g ∂Measure.infinitePi fun z => ((face φ κ).ν z).toMeasure) ≤ lazy (face φ κ).ν p (fun _ => none) true :=
    (iInf_le _ fun g => Common.fixed g p true).trans ((iInf_le _ ms).trans ((iInf_le _ le).trans mean.ge))
  refine ⟨ENNReal.toReal_mono (PMF.apply_ne_top _ _) up, fun all => congrArg ENNReal.toReal (le_antisymm up ?_)⟩
  exact le_iInf fun u => le_iInf fun _ => le_iInf fun h => mean.le.trans (lintegral_mono fun g => (eq all g).ge.trans (h g))
theorem beside_calls (x : Key) {p : Tie.Below φ κ α} {n} : (Law.Calls Sum.isLeft p n → Law.Calls Sum.isLeft (p.via (beside x)) n) ∧
    (Law.Calls (!Sum.isLeft ·) p n → Law.Calls (!Sum.isLeft ·) (p.via (beside x)) n) :=
  ⟨fun h => Law.calls_mono (calls_via (k := 1) h fun | .inl _ | .inr _ => ⟨le_rfl, fun _ => trivial⟩) (by omega),
    fun h => Law.calls_mono (calls_via (k := 1) h fun | .inl _ | .inr _ => ⟨le_rfl, fun _ => trivial⟩) (by omega)⟩
theorem calls_over {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} (F : (x : Q) → σ → Prog Q' R' (R x × σ)) (c : Q → Bool) (c' : Q' → Bool) (w : ℕ)
    (h : ∀ x f, Law.Calls c' (F x f) (w * (c x).toNat)) : ∀ (p : Prog Q R α) f n, Law.Calls c p n → Law.Calls c' (p.serve F f) (w * n)
  | .ret _, _, _, _ => trivial
  | .draw _ k, f, n, a => fun b hb => calls_over F c c' w h (k b) f n (a b hb)
  | .ask x k, f, n, a => calls_le (h x f) (fun r => calls_over F c c' w h (k r.1) r.2 _ (a.2 _))
      (by rw [← Nat.mul_add, Nat.add_sub_cancel' a.1])
theorem carries (R : Refines) : Carries := fun _ _ hρ _ code hc A =>
  ⟨fun k least weak hw => chance_le R hρ code hc k least weak hw A,
    fun q h vk => Law.calls_map.2 (Law.calls_mono (calls_over (front vk) Sum.isLeft Sum.isLeft 1
      (fun | .inl _, _ => ⟨le_rfl, fun _ => trivial⟩ | .inr y, f => (beside_calls y.2).1 (front_moves vk y.1 f).1) _ _ q (h vk)) (by omega)),
    fun N h vk => Law.calls_map.2 (calls_over (front vk) (!·.isLeft) (!·.isLeft) 2
      (fun | .inl _, _ => ⟨le_rfl, fun _ => trivial⟩ | .inr y, f => (beside_calls y.2).2 (front_moves vk y.1 f).2) _ _ N (h vk))⟩
theorem bounded (c : Carries) (h : Hedge.Numbers) : Bounded := fun φ ρ hρ κ code hc U i k pre weak w cap A qH qM calls sends =>
  have c := c φ ρ hρ κ code hc A
  have b := h ρ (served_rows hρ) _ U i _ k pre cap weak (toModel A) qH _ (c.2.1 qH calls) (c.2.2 qM sends)
  have u (least) := (c.1 k least weak w).1
  ⟨fun δ d g => ⟨(u True).trans (b.1 δ d g).1, (u False).trans (b.1 δ d g).2⟩, (u True).trans b.2.1, (u False).trans b.2.2⟩
end Rime.Tie.Hedged
