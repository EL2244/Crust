import Pingo.Game.Contents.Moves
import Pingo.Game.Wire.Top

/-! # Pingo: a block is steered on a message only once a complete content holds it -/
noncomputable section
namespace Pingo.Game.Contents
open Classical Finset Function
open Common Common.Threshold Coin Relation Pingo.Contents
variable {Γ : Family} {α : Type} {X : Ctx Γ} {B : Set (Party Γ × Content Γ)} {c : Config (scheme Γ)} {s s' : Mir Γ} {L L' : Rec Γ}

/-- Each binding in the ledger is in the record `B` of the game, and each message was steered on a content that holds its digest. -/
structure Tracks (X : Ctx Γ) (B : Set (Party Γ × Content Γ)) (s : Mir Γ) (L : Rec Γ) : Prop where
  bound : ∀ ct j, s.ledger.Has (.bind ct j) → ∀ y ∈ s.ledger.place ct, ∃ r tr b mu cm d,
    (y.2.2.S j, ⟨y.2.2, y.1, y.2.1, ct, r⟩) ∈ B ∧ r.1.length < 256 ∧ L.Gave (.content tr b mu cm d) ct ∧ L.Digests X.p.key (format r) mu
  msgs : ∀ m ∈ s.truth.msgs, ∃ ct p z tr b mu cm d, s.ledger.Has (.opens ct p (some (m, z))) ∧
    L.Gave (.content tr b mu cm d) ct ∧ L.Digests X.p.key m mu

theorem Tracks.step (T : Tracks X B s L) (F : X.Fine c s' L') (r : L <:+ L') {x a} (m : Moved X x s a s' L') :
    Tracks X (B ∪ bindings (scheme Γ) id (fun i => (c.state i).desk) x a) s' L' := by
  obtain ⟨h, N, D⟩ := F.rest
  suffices ∀ o, Adds o s s' → (∀ ct j m, o = some (ct, j, m) → ∃ z : Content Γ, z.ct = ct ∧ format z.msg = m ∧
      (z.L.S j, z) ∈ bindings (scheme Γ) id s'.book.desk x a ∧
      ∃ tr mu cm d, L'.Gave (.content tr z.b mu cm d) z.ct ∧ L'.Digests X.p.key (format z.msg) mu) → Tracks X _ s' L' from
    m.elim (this _ · nofun) fun ⟨z, j, ad, k⟩ => this _ ad fun _ _ _ e => by cases e; exact ⟨z, rfl, rfl, k⟩
  refine fun o ad new => ⟨fun ct j e y hy => (ad.binds ct j e).elim (fun e => ?_) fun ⟨m, e⟩ => ?_,
    fun m e => (ad.msgs m e).elim (fun e => ?_) fun ⟨ct, j, p, z, e, k⟩ => ?_⟩
  · rw [place_now N.legal ad.ledger (bind_place (N.legal.of_suffix ad.ledger) e)] at hy
    obtain ⟨u, tr, b, mu, cm, d, k, short, gc, dg⟩ := T.bound ct j e y hy
    exact ⟨u, tr, b, mu, cm, d, .inl k, short, gc.mono r, dg.mono r⟩
  · obtain ⟨⟨Y, pid, b, ct, u⟩, rfl, rfl, k, tr, mu, cm, d, gc, dg⟩ := new ct j m e
    rcases x with _ | ⟨i, n, _ | y'⟩ | _ | _ <;> try exact k.elim
    rcases a with _ | a
    · exact k.elim
    obtain ⟨rfl, n', cm', σ, j', z, l, tr', rfl, ap, pl, rfl, hb, ct'⟩ := k
    obtain ⟨good, seat, -, -, ok⟩ := D.pool _ _ _ pl
    obtain rfl : j' = j := Y.S.injective seat
    have blk := ok.2.2.2.2.2.2.2 b hb
    have pc : s'.ledger.place ct = some (z.pid, b, Y) := by
      rcases v : z.block b with _ | _ | _ | _ | _ | _ | _ | _ <;> rw [v] at ct' blk <;> cases ct'
      exacts [blk.2.1.1, blk.2.2.1.1]
    cases pc.symm.trans hy
    refine ⟨u, tr, b, mu, cm, d, .inr ⟨rfl, ?_⟩, (D.approved _ _ _ ap).2, gc, dg⟩
    exact (congrArg (Desk.Binds · n _ _) (F.same.state _ good).2.2.1).mpr ⟨n', cm', σ, j', z, l, tr', rfl, ap, pl, rfl, hb, ct'⟩
  · obtain ⟨ct, p, z, tr, b, mu, cm, d, ⟨v, k⟩, gc, dg⟩ := T.msgs m e
    exact ⟨ct, p, z, tr, b, mu, cm, d, ⟨v, ad.ledger.subset k⟩, gc.mono r, dg.mono r⟩
  · obtain ⟨u, rfl, rfl, -, tr, mu, cm, d, gc, dg⟩ := new ct j m e
    exact ⟨_, p, z, tr, _, mu, cm, d, k, gc, dg⟩

/-- A message on which a block was steered is held by a complete content. -/
theorem Tracks.complete (T : Tracks X B s L) (F : X.Fine c s L) (nb : ¬ Broken X.C s L) {m : Bytes × Bytes} (short : m.1.length < 256)
    (e : format m ∈ s.truth.msgs) : ∃ x : Content Γ, x.msg = m ∧ x.Complete X.C B := by
  obtain ⟨h, N, -⟩ := F.rest
  obtain ⟨ct, p, z, tr, b, mu, cm, d, k, gc, dg⟩ := T.msgs _ e
  obtain ⟨-, y, hy, -, all⟩ := N.legal.backed k
  refine ⟨⟨y.2.2, y.1, y.2.1, ct, m⟩, rfl, fun j good => ?_⟩
  obtain ⟨r, _, _, _, _, _, k, short', gc', dg'⟩ := T.bound ct j ((all rfl).2 j good).1 y hy
  cases gc.inj gc' F.tabs.once fun q => nb (.inl (.inl q))
  exact format_inj short' short (dg'.inj dg fun q => nb (.inl (.inr (.inr (.inl q))))) ▸ k

/-- The answers of the game, with the record. -/
abbrev host (Γ : Family) := noting (Model.static (S := scheme Γ) fun _ => Γ.row.f).answer fun x a g =>
  bindings (scheme Γ) id (fun i => (g.state i).desk) x a
theorem whole (keeps : ∀ x, X.Keeps x) (q : Common.Prog (Move (scheme Γ)) Move.Reply α) (F : X.Fine c s L) (T : Tracks X B s L) :
    X.Both (fixed X.g (q.serve (host Γ) (c, B))) (fun s => q.serve (M.move X.C X.p X.part) s) s L
      fun a b s' L' => a.1 = b ∧ X.Fine a.2.1 s' L' ∧ Tracks X a.2.2 s' L' := by
  induction q generalizing c s L B with
  | ret a => exact Coupled.pure (.inr ⟨rfl, F, T⟩)
  | draw l k ih => exact coupled_seq (coupled_self l) fun a b e => e.1 ▸ ih a F T
  | ask x k ih =>
    have one : X.Both (fixed X.g (host Γ x (c, B))) (M.move X.C X.p X.part x) s L
        fun a b s' L' => a.1 = b ∧ X.Fine a.2.1 s' L' ∧ Tracks X a.2.2 s' L' := by
      rw [host, noting, fixed_map]
      refine .map_real (.whole (((keeps x c s L F).and (moved F x)).mono ?_))
      rintro a _ s' L' ⟨⟨rfl, F'⟩, m⟩ - g
      exact ⟨rfl, F', T.step F' g.record m⟩
    have := one.seq (k := fun r => fixed X.g ((k r.1).serve (host Γ) r.2))
      (f := fun b s => (k b).serve (M.move X.C X.p X.part) s) (Q := fun a b s' L' => a.1 = b ∧ X.Fine a.2.1 s' L' ∧ Tracks X a.2.2 s' L')
      (fun a b s' L' e => by obtain ⟨rfl, e⟩ := e; exact ih a.1 e.1 e.2)
      fun b => Steady.serve (fun _ => inferInstance) _
    rwa [← fixed_seq] at this

/-- On each table, a forgery shows in the mirror. -/
theorem follows (C : Finset (Party Γ)) (A : Adversary (scheme Γ) (Forgery (types Γ))) (g : Table Γ) (row : Lasting.OnLine Γ.row)
    (few : #C ≤ Γ.row.f) :
    fixed g (game (scheme Γ) id (·.desk) C A) True ≤ fixed g ((fun r => Flawed C r ∨ Passed r) <$> mirrored C A) True := by
  suffices c : Coupled (fun a b : Prop => a → b) 1 0 (fixed g (game (scheme Γ) id (·.desk) C A))
      (fixed g ((fun r => Flawed C r ∨ Passed r) <$> mirrored C A)) by
    simpa only [one_mul, add_zero, mean_ind_true] using c ind ind ind_le_one fun _ _ => ind_mono
  simp only [game, mirrored, mirror, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, _root_.map_bind, serve_seq, serve_sample, bind_map_left, fixed_seq, fixed_sample]
  refine coupled_seq (coupled_self _) ?_; rintro a _ ⟨rfl, -⟩
  refine coupled_seq (coupled_self _) ?_; rintro d _ ⟨rfl, -⟩
  refine coupled_seq (coupled_self _) ?_; rintro T _ ⟨rfl, -⟩
  refine coupled_seq (coupled_self _) ?_; rintro E _ ⟨rfl, -⟩
  let X : Ctx Γ := ⟨g, C, ⟨(a, image a.2 d.1), d.2.1⟩, d.2.2, row, few⟩
  have := whole (B := ∅) (keeps_all keepsOracle keepsIdeal keepsCommand keepsCoins keepsRoots keepsToss keepsReady keepsCommit
    keepsReveal keepsScore keepsProve keepsAnswer Γ X) (A (X.p, opening C X.p d.2.2)) (Ctx.first T E) ⟨fun _ _ => nofun, nofun⟩
  refine coupled_seq (Rel := fun a b => Broken C b.1.2 b.2 ∨ a.1 = b.1.1 ∧ X.Fine a.2.1 b.1.2 b.2 ∧ Tracks X a.2.2 b.1.2 b.2) ?_ ?_
  · refine (congrArg (fun v => Coupled _ 1 0 (fixed g ((A (_, v)).serve _ _)) _) (funext fun i => ?_)).mpr this
    rw [opening]
  rintro ⟨f, c, B⟩ ⟨⟨f', s⟩, L⟩ k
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
  simp only [Model.valid, fixed_seq, fixed_map, fixed_pure, serve_pure, PMF.pure_map]
  refine (congrArg (fun q => Coupled _ 1 0 (((PMF.map _ q).bind _).bind _) _) e').mpr ?_
  rw [e, PMF.pure_map, PMF.pure_bind, PMF.pure_bind, PMF.pure_bind]
  refine Coupled.pure fun ⟨⟨⟨short, ok⟩, safe⟩, new⟩ => ?_
  by_cases nb : Broken C s L
  · exact nb.imp (·.mono (List.suffix_append _ _)) fun k => ⟨once k.1, .inr k.2⟩
  obtain ⟨rfl, F, T⟩ := k.resolve_left nb
  have o : f.origin = holding X.p := safe.1.elim (fun e => F.same.pub ▸ e) fun ⟨_, _, i, _, n, _, _, k⟩ => (F.same.quiet i n _ k).elim
  exact .inr ⟨once F.tabs.once, .inl ⟨(show f.origin.key = X.p.key.pk by rw [o]; rfl) ▸ ok, fun m => new (T.complete F nb short m)⟩⟩

theorem wireHop : WireHopAt Pingo.Contents.forgery := fun Γ C h deal A N hp hN =>
  (rom_le_of_fixed fun g => follows C A g hp.row hp.few).trans
    (((rom Γ).pr_le_add_of_imp (mirrored C A) (A := fun r => Flawed C r ∨ Passed r) fun _ _ => id).trans
      (add_le_add (rare mirrorCounts Γ C A N hp.row hN) (minted Γ C h A hp.fits)))
end Pingo.Game.Contents
