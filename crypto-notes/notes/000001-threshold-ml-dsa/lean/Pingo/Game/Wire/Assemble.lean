import Pingo.Game.Wire.Logic

/-! # Pingo: calls of oracles keep the likeness, and the moves join to a whole run -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function
open Common Common.Threshold Coin Relation
variable {Γ : Family} {α : Type}

theorem keepsOracle_of (hc : Calls) (hu : Unmoved) : KeepsOracle := fun Γ X z c s L F => by
  obtain ⟨h, N, D⟩ := F.rest
  refine Ctx.Both.of_tri (a := (X.g z, c)) (Ctx.Tri.oracle hc hu ⟨F.fine, F.tabs, N⟩ (.inl F.shut) fun s' L' H q _ => ?_)
  obtain ⟨-, u2, u3, -, u5⟩ := hu Γ X s L s' L' h q
  have d : s'.book.desk = s.book.desk := by rw [q.book]
  have e : s'.book.begun = s.book.begun := by rw [q.book]
  refine ⟨rfl, H.fine, H.tabs, u2 F.shut, ⟨h, H.names, fun i n r p => ?_, by rw [d, e]; exact D.approved⟩, u5 c F.same⟩
  obtain ⟨a1, a2, a3, a4, k⟩ := D.pool i n r (d ▸ p)
  exact ⟨a1, a2, e ▸ a3, a4, u3 _ _ _ _ k⟩

theorem Trace.of_noDraw {Z : Type} {V : Z → Type} (g : (z : Z) → V z) {p : Common.Prog Z V α} (h : NoDraw p) :
    ∃ a l, Trace g p a l := by
  induction p with
  | ret a => exact ⟨a, [], .ret a⟩
  | draw => exact h.elim
  | ask z k ih => exact let ⟨a, l, t⟩ := ih _ (h (g z)); ⟨a, z :: l, .ask z t⟩
theorem Trace.hashed {g : Table Γ} {q : Common.P α} {a l} (h : Trace (hashOn g) q a l) (L : Rec Γ) :
    hashed g q L = .pure (a, (l.map fun y => ⟨.fips y, hashOn g y⟩).reverse ++ L) := by
  induction h generalizing L with
  | ret a => rfl
  | ask y _ ih => exact (ih (⟨.fips y, hashOn g y⟩ :: L)).trans (by simp)
theorem Trace.on_fips {g : Table Γ} {q : Common.P α} {a l} (h : Trace (hashOn g) q a l) :
    fixed g (q.via fun y => Common.call (R := Ora.Ans) (.other (.fips y))) = .pure a := by
  induction h with
  | ret a => rfl
  | ask y _ ih => exact ih

theorem format_inj {m m' : Bytes × Bytes} (h : m.1.length < 256) (h' : m'.1.length < 256) (e : format m = format m') : m = m' := by
  simp only [format, List.cons_append, List.cons.injEq, true_and, Fin.ext_iff, Fin.val_ofNat] at e
  exact Prod.ext (List.append_inj e.2 (by omega)).1 (List.append_inj e.2 (by omega)).2

namespace Ctx
variable {X : Ctx Γ}
theorem first (T E) : X.Fine ⟨⟨X.p, X.C.toList.map .corrupt⟩,
    fun i => ⟨X.p, X.part i, ⟨fun _ => none, fun _ => none⟩, fun _ => ⟨fun _ _ => none, 0⟩⟩, ⟨T, E, fun _ _ _ => False, fun _ _ _ => none⟩⟩
    ⟨{}, [], False, { tapes := T, fair := E }⟩ [] := by
  refine ⟨id, ?_, fun _ _ h => h.elim, ⟨⟨fun _ _ => none, fun _ _ => none, fun _ _ => none⟩, ?_, ?_⟩, ?_⟩ <;> constructor <;>
    simp [Rec.Has, Rec.Gave, Rec.Once, Ledger.Has, Ledger.layout, Ledger.listed, Ledger.place, Ledger.scene, Ledger.twist,
      Ledger.scored, Ledger.tossed, Ledger.proved, VaultOk, Log.Corrupt, Log.Started, Log.Noted]
theorem whole (keeps : ∀ x, X.Keeps x) (q : Common.Prog (Move (scheme Γ)) Move.Reply α) {c s L} (F : X.Fine c s L) :
    X.Both (fixed X.g (q.serve (Model.static fun _ => Γ.row.f).answer c)) (fun s => q.serve (M.move X.C X.p X.part) s) s L
      fun a b s' L' => a.1 = b ∧ X.Fine a.2 s' L' := by
  induction q generalizing c s L with
  | ret a => exact Coupled.pure (.inr ⟨rfl, F⟩)
  | draw l k ih => exact coupled_seq (coupled_self l) fun a b e => e.1 ▸ ih a F
  | ask x k ih =>
    have := (keeps x c s L F).seq (k := fun r => fixed X.g ((k r.1).serve (Model.static fun _ => Γ.row.f).answer r.2))
      (f := fun b s => (k b).serve (M.move X.C X.p X.part) s) (Q := fun a b s' L' => a.1 = b ∧ X.Fine a.2 s' L')
      (fun a b s' L' e => by obtain ⟨rfl, e⟩ := e; exact ih a.1 e)
      fun b => Steady.serve (fun _ => inferInstance) _
    rwa [← fixed_seq] at this
/-- A win at level 4 names the dealt key and a message on which no attempt was steered. -/
theorem Fine.verdict {c s L} (F : X.Fine c s L) {f : Forgery (types Γ)} (short : f.msg.1.length < 256)
    (P : (Model.static fun _ => Γ.row.f).Protects c.log (strictAt 4) f.origin)
    (N : (Model.static fun _ => Γ.row.f).New c.log c.log.Approved false 4 f) :
    f.origin.key = X.p.key.pk ∧ format f.msg ∉ s.truth.msgs := by
  obtain ⟨h, Na, D⟩ := F.rest
  have S := F.same
  have o : f.origin = holding X.p := P.1.elim (fun e => S.pub ▸ e) fun ⟨_, _, i, _, n, _, _, k⟩ => (S.quiet i n _ k).elim
  refine ⟨by rw [o]; rfl, fun m => N _ .first ?_⟩
  obtain ⟨Y, hY⟩ := Na.msgs _ m
  have ok (i) (hi : i ∈ univ.map Y.S.toEmbedding) (hc : i ∉ X.C) :
      c.log.Approved i ⟨holding X.p, univ.map Y.S.toEmbedding, f.msg, none⟩ := by
    obtain ⟨j, -, rfl⟩ := mem_map.1 hi
    obtain ⟨n, r, e, k⟩ := hY j hc
    obtain rfl := format_inj (D.approved _ _ _ e).2 short k
    exact ⟨_, rfl, n, S.approved _ _ _ e⟩
  have bad (i) (hc : i ∈ X.C) : ¬ (Model.static fun _ => Γ.row.f).Honest c.log f.origin i :=
    fun k => k.2 ⟨i, rfl, (S.corrupt i).2 hc, fun q => q.1⟩
  refine ⟨⟨holding X.p, univ.map Y.S.toEmbedding, f.msg, none⟩, ⟨o.symm, rfl⟩, ?_, fun i hi k => ok i hi fun q => bad i q k,
    fun q => nomatch q⟩
  refine le_trans ?_ (card_le_card (s := univ.map Y.S.toEmbedding) fun i hi => mem_filter.2 ⟨by rw [o]; exact mem_univ _, ?_⟩)
  · rw [o]; simp [holding]
  · exact (Classical.em (i ∈ X.C)).elim (fun q => .inr (bad i q)) fun q => .inl (ok i hi q)
end Ctx

theorem assembles : Assembles := fun _ keeps Γ C A g row few => by
  intro Mo
  suffices c : Coupled (fun a b : Prop => a → b) 1 0 (fixed g (Mo.game C (Mo.unapproved 4) A))
      (fixed g ((fun r => Flawed C r ∨ Passed r) <$> mirrored C A)) by
    simpa only [one_mul, add_zero, mean_ind_true] using c ind ind ind_le_one fun _ _ => ind_mono
  simp only [Model.game, Model.play, mirrored, mirror, bind_assoc, pure_bind, map_bind, serve_seq, serve_sample, bind_map_left,
    fixed_seq, fixed_sample]
  refine coupled_seq (coupled_self _) ?_; rintro a _ ⟨rfl, -⟩
  refine coupled_seq (coupled_self _) ?_; rintro d _ ⟨rfl, -⟩
  refine coupled_seq (coupled_self _) ?_; rintro T _ ⟨rfl, -⟩
  refine coupled_seq (coupled_self _) ?_; rintro E _ ⟨rfl, -⟩
  let X : Ctx Γ := ⟨g, C, ⟨(a, image a.2 d.1), d.2.1⟩, d.2.2, row, few⟩
  have := Ctx.whole (keeps Γ X) (A (X.p, opening C X.p d.2.2)) (Ctx.first T E)
  refine coupled_seq (Rel := fun a b => Broken C b.1.2 b.2 ∨ a.1 = b.1.1 ∧ X.Fine a.2 b.1.2 b.2) ?_ ?_
  · refine (congrArg (fun v => Coupled _ 1 0 (fixed g ((A (_, v)).serve _ _)) _) (funext fun i => ?_)).mpr this
    rw [opening]
  rintro ⟨f, c⟩ ⟨⟨f', s⟩, L⟩ k
  have acc (k : PK) (f : Forgery (types Γ)) := Trace.of_noDraw (hashOn g) (p := accepts call 55 k (format f.msg) f.sig)
    fun _ _ _ _ => trivial
  choose acc l tr using acc
  have e := (tr X.p.key.pk f').hashed L
  have e' := (congrArg (fixed g) (via_accepts' ..)).symm.trans (tr f.origin.key f).on_fips
  simp only [hashed, via_accepts', via_call] at e
  have once : L.Once → Rec.Once (((l X.p.key.pk f').map fun y => ⟨.fips y, hashOn g y⟩).reverse ++ L) := fun o => by
    have : ∀ m : List Bytes, Rec.Once ((m.map fun y => (⟨.fips y, hashOn g y⟩ : Σ c : Cal Γ, c.Ans)) ++ L) := fun m => by
      induction m with
      | nil => exact o
      | cons y m ih => exact ih
    exact List.map_reverse ▸ this _
  simp only [Model.unapproved, Model.forged, Model.valid, fixed_seq, fixed_map, fixed_pure, serve_pure, PMF.pure_map]
  refine (congrArg (fun q => Coupled _ 1 0 (((PMF.map _ q).bind _).bind _) _) e').mpr ?_
  rw [e, PMF.pure_map, PMF.pure_bind, PMF.pure_bind, PMF.pure_bind]
  refine Coupled.pure fun ⟨⟨⟨short, ok⟩, safe⟩, new⟩ => ?_
  rcases k with (k | k) | ⟨rfl, F⟩
  · exact .inl (k.mono (List.suffix_append _ _))
  · exact .inr ⟨once k.1, .inr k.2⟩
  · obtain ⟨q, m⟩ := F.verdict short safe new
    exact .inr ⟨once F.tabs.once, .inl ⟨q ▸ ok, m⟩⟩
end Pingo.Game
