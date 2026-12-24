import Common.Hops.Proof.ToolsHold
import MoulinMajority.Strong.Proof.Undo
/-! # A valid signature at an unwritten point is a key-only forgery -/
open Common Moulin.Proof
noncomputable section
namespace MoulinMajority.Strong.Spare
open Classical Function Shared.Games MoulinMajority.Reduction
open Common.Hop (fixed_bind fixed_map fixed_pure)
open Moulin.Proof.Box (Caps Attempts Attempt Stage)
open Moulin.Proof.Chain (Cover rate centre width eCell swapped)
open Moulin.Proof.Chain.Dither (rd muOf pickAt pickOf one_le_swapped)
open Shared.Gauss (Chal Key)
open Shared.Gauss.Numbers (gaussAt coin)
open scoped ENNReal
attribute [local irreducible] least Moulin.Proof.moved Moulin.Proof.first
open Common.Hop (leaves_true leaves_bind leaves_map spends_of calls_one avg_le_avg bind_true)
open Common.Hop (tools)
open Shared.Gauss.Core (support_fixed leaves_mono)
open Shared.Gauss.Four Shared.Gauss.Tidy
open Shared.Gauss.Share (leaves_logger)
open MoulinMajority.KeyOnly (Cells Rare Log logs Watched Names odds' length_pk rare_of)
variable (C : Caps)

/-! ## What the simulator writes -/
theorem shape (r pk T no i m Wq t set) : sparse C r pk T (.commit no i m Wq) (t, set) = pure none ∨ ∃ f,
    sparse C r pk T (.commit no i m Wq) (t, set) = digest (Chain.read set) pk m >>= f ∧ ∀ mu, Leaves (fun y => ∀ z ∈ y,
      z.2.1.mus = mu :: t.mus ∧ (z.2.2 = set ∨ ∃ w o, z.2.2 = update set (mu ++ w1Encode w) (some o))) (f mu) := by
  simp only [sparse]; split
  swap; · exact .inl rfl
  split_ifs
  swap; · exact .inl rfl
  refine .inr ⟨_, rfl, fun mu v b => ?_⟩
  have rest (o : Option (Out × Chal)) {β : Type} {E : β → Prop} (k : W → Option Pick → β) (h : ∀ w p, E (k w p)) (Z) : Leaves E
      ((o.elim (sample (unif W)) fun o => pure (Common.image pk.A Z - scale o.2 T) : P W) >>= fun w =>
        pickOffset r (Chain.read set) pk.A mu (enc' 14 (w + Wq)) >>= fun p => pure (k w p)) :=
    leaves_bind (leaves_true _) fun w _ => leaves_bind (leaves_true _) fun p _ => h w p
  cases b
  · exact fun Z => rest none _ (fun w p => by rintro _ ⟨⟩; exact ⟨rfl, .inl rfl⟩) Z
  · show Leaves _ (seek set 4096 >>= _)
    refine leaves_bind (leaves_true _) fun o _ Z => rest o _ (fun w p => ?_) Z
    rintro _ ⟨⟩
    rcases o with _ | o <;> rcases p with _ | p
    exacts [⟨rfl, .inl rfl⟩, ⟨rfl, .inl rfl⟩, ⟨rfl, .inl rfl⟩, ⟨rfl, .inr ⟨_, _, rfl⟩⟩]
theorem still {u} (hu : Other (.use u)) (r pk T t set) :
    Leaves (fun y => ∀ z ∈ y, z.2.1.mus = t.mus ∧ z.2.2 = set) (sparse C r pk T u (t, set)) := by
  cases u with
  | commit => exact (hu _ _ _ _ rfl).elim
  | block no a => simp only [sparse, simulate]; split_ifs; exacts [fun _ => by rintro _ ⟨⟩; exact ⟨rfl, rfl⟩, nofun]
  | test no i c => simp only [sparse]; change ∀ z ∈ (_ : Option _), _; split; exacts [by rintro _ ⟨⟩; exact ⟨rfl, rfl⟩, nofun]
  | release no i =>
    simp only [sparse]; change ∀ z ∈ (_ : Option _), _; split
    · split_ifs; exacts [by rintro _ ⟨⟩; exact ⟨rfl, rfl⟩, by rintro _ ⟨⟩; exact ⟨rfl, rfl⟩, nofun]
    · nofun
theorem other_or (u : IdealSigner.Use) : Other (.use u) ∨ ∃ no i m Wq, u = .commit no i m Wq := by
  cases u; exacts [.inl nofun, .inr ⟨_, _, _, _, rfl⟩, .inl nofun, .inl nofun]
theorem sparse_cells (r pk T u t set) (h : Cells t.mus set) : Leaves (fun y => ∀ z ∈ y, Cells z.2.1.mus z.2.2) (sparse C r pk T u (t, set)) := by
  rcases other_or u with hu | ⟨no, i, m, Wq, rfl⟩
  · exact leaves_mono (still C hu ..) fun y e z hz => by rw [(e z hz).1, (e z hz).2]; exact h
  rcases shape C r pk T no i m Wq t set with e | ⟨f, e, k⟩ <;> rw [e]
  · nofun
  refine leaves_bind (P := fun mu : Bytes => mu.length = 64) (leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ =>
    length_take64 _) fun mu l => leaves_mono (k mu) fun y e z hz x hx => ?_
  obtain ⟨a, b⟩ := e z hz
  have old (c : set x ≠ none) : ∃ mu ∈ z.2.1.mus, mu.length = 64 ∧ ∃ w, x = mu ++ w1Encode w :=
    let ⟨n, hn, e⟩ := h x c; ⟨n, a ▸ List.mem_cons_of_mem _ hn, e⟩
  rcases b with b | ⟨w, o, b⟩ <;> rw [b] at hx
  · exact old hx
  · by_cases c : x = mu ++ w1Encode w
    exacts [⟨mu, a ▸ List.mem_cons_self, l, w, c⟩, old (update_of_ne c (some o) set ▸ hx)]
theorem reply_cells (x) (s : Chain.State) (h : Cells s.tries.mus s.set) :
    Leaves (fun v => Cells v.2.tries.mus v.2.set) (reply (sparse C) x s) := by
  cases x with
  | hashCall y => exact leaves_map _ fun _ => h
  | publish => simp only [reply]; change Cells (_ : Chain.State).tries.mus _; split_ifs <;> exact h
  | use u =>
    simp only [reply]; split
    · exact leaves_bind (sparse_cells C _ _ _ u _ _ h) fun | some _, k => k _ rfl | none, _ => h
    · exact h

/-! ## The split of the last step -/
def played (l : Many → Chain.State → P Bool) : Game Mat Reduction.Ask.Reply Many :=
  .on (fun _ : Bytes => unif Out) KeyOnly.start (reply (sparse C)) l
def checks (pk : PK) (o : Many) (s : Chain.State) : P Bool :=
  unwritten C o s >>= fun f => (fun b : Prop => decide b) <$> KeyOnly.accepts call 55 pk f.1 f.2
def named (o : Many) (s : Chain.State) : P Bool := s.named.elim (pure false) fun n => checks C (s.pk n.2) o s
def fixedTr (_ : Many) (s : Chain.State) : P Bool := KeyOnly.fixedTr (none, []) s
theorem valid_free {g : Bytes → Out} {mus set pk m σ} (h : Cells mus set) (tr : take 64 (g (PK.encode pk)) ∉ mus)
    (ok : Valid (rd g set) pk m σ) (new : set (spot (rd g set) pk m σ) = none) : Valid g pk m σ := by
  have at' {y} (e : set y = none) : rd g set y = g y := by rw [rd, e]; rfl
  have e : spot (rd g set) pk m σ = spot g pk m σ := by
    unfold spot Shared.Gauss.Core.muOf Shared.Gauss.Core.highOf
    rw [at' (y := pk.encode) (h.free (by rw [length_pk]; decide)), at' (h.fresh (length_take64 _) tr),
      at' (y := σ.ct) (h.free (by rw [ok.1.2, length_take48]; decide))]
  rwa [Valid, at' new, e] at ok
theorem split_end (B : Inner) : (spared C).chance B ≤ (played C (named C)).chance B + (played C fixedTr).chance B := by
  refine last_le _ (fun _ s => Cells s.tries.mus s.set) (fun g y hy => ?_) (fun g x s h => support_fixed g (reply_cells C x s h))
    (fun g o s h => ?_) B
  · obtain ⟨A, t, e⟩ := KeyOnly.ends_start g y hy; rw [e]; exact fun x hx => (hx rfl).elim
  rw [fixed_someAt]
  by_cases w : WinsAt C (rd g s.set) (s.set · = none) o s
  swap; · rw [decide_eq_false w, PMF.pure_apply_of_ne _ _ (by decide)]; exact zero_le
  refine (PMF.coe_le_one ..).trans ?_
  obtain ⟨n, hn, ok, σ, hσ, new⟩ := w
  have hn : s.named = some n := hn
  by_cases tr : take 64 (g (s.pk n.2).encode) ∈ s.tries.mus
  · refine le_add_left (le_of_eq (Eq.symm ?_))
    simp only [fixedTr, KeyOnly.fixedTr, hn, Option.elim]
    exact (congrArg (fun b => PMF.pure b true) (@decide_eq_true _ (_) tr)).trans (PMF.pure_apply_self _)
  refine le_add_right (le_of_eq (Eq.symm ?_))
  simp only [named, checks, unwritten, hn, Option.elim, fixed_bind, fixed_map, fixed_marked, PMF.pure_map, PMF.pure_bind]
  rw [show fixed g (KeyOnly.accepts call 55 _ _ _) = _ from fixed_accepts g (fun _ => none) .., PMF.pure_map]
  rcases e : List.find? (fun x : Sig × Bytes => decide (s.set x.2 = none)) _ with _ | x
  · exact (List.find?_eq_none.1 e _ (List.mem_map_of_mem hσ) (decide_eq_true new)).elim
  obtain ⟨σ', m', rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some e)
  have := valid_free h tr (ok σ' m') (of_decide_eq_true (List.find?_some (p := fun x : Sig × Bytes => decide (s.set x.2 = none)) e))
  exact (congrArg (fun b => PMF.pure b true) (@decide_eq_true _ (_) this)).trans (PMF.pure_apply_self _)

/-! ## The digest of the key among the digests of messages -/
theorem sparse_met (g : Bytes → Out) (r pk T u t set) (L : Log) (h : Cells t.mus set) (hm : take 64 (g (PK.encode pk)) ∈ t.mus → KeyOnly.Met L) :
    Shared.Gauss.Four.Ends g ((sparse C r pk T u (t, set)).serve logs L) fun v =>
      L ⊆ v.2 ∧ ∀ y ∈ v.1, take 64 (g pk.encode) ∈ y.2.1.mus → KeyOnly.Met v.2 := by
  have same {p : P (Option (u.Value × Attempts × Cover))} (l : Leaves (fun v => ∀ y ∈ v, y.2.1.mus = t.mus) p) :
      Shared.Gauss.Four.Ends g (p.serve logs L) fun v => L ⊆ v.2 ∧ ∀ y ∈ v.1, take 64 (g pk.encode) ∈ y.2.1.mus → KeyOnly.Met v.2 := fun v hv =>
    let ⟨a, b⟩ := support_fixed g (leaves_logger _ l L) v hv; ⟨b, fun y hy e => (hm (a y hy ▸ e)).mono b⟩
  rcases other_or u with hu | ⟨no, i, m, Wq, rfl⟩
  · exact same (leaves_mono (still C hu ..) fun y e z hz => (e z hz).1)
  rcases shape C r pk T no i m Wq t set with e | ⟨f, e, k⟩ <;> rw [e]
  · exact same nofun
  rw [Up.serve_bind]
  have dig : Shared.Gauss.Four.Ends g ((digest (Chain.read set) pk m).serve logs L) fun v =>
      L ⊆ v.2 ∧ (take 64 (g pk.encode) ∈ v.1 :: t.mus → KeyOnly.Met v.2) := by
    have e1 : Chain.read set pk.encode = call pk.encode := by rw [Chain.read, h.free (by rw [length_pk]; decide)]; rfl
    unfold digest
    rw [e1]
    show Shared.Gauss.Four.Ends g ((Chain.read set (take 64 (g pk.encode) ++ m) >>= fun o => pure (take 64 o)).serve logs
      (⟨pk.encode, g pk.encode⟩ :: L)) _
    by_cases tr : take 64 (g pk.encode) ∈ t.mus
    · exact fun v hv => let b := List.Subset.trans (List.subset_cons_self ..) (support_fixed g (leaves_logger _ (leaves_true _) _) v hv).2
        ⟨b, fun _ => (hm tr).mono b⟩
    · rw [Chain.read, h.fresh (length_take64 _) tr]
      refine ends_pure (g := g) (Z := Bytes) ⟨fun _ e => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e), fun e => ?_⟩
      rcases List.mem_cons.1 e with e | e
      · dsimp only at e
        exact ⟨⟨take 64 (g pk.encode) ++ m, g (take 64 (g pk.encode) ++ m)⟩, List.mem_cons_self, rare_of (m := m) (length_take64 _) e⟩
      · exact (tr e).elim
  refine ends_bind dig fun v ⟨a, b⟩ w hw => ?_
  have := support_fixed g (leaves_logger _ (k v.1) v.2) w hw
  exact ⟨List.Subset.trans a this.2, fun y hy e => (b ((this.1 y hy).1 ▸ e)).mono this.2⟩
theorem reply_met (g : Bytes → Out) (x) (s : Chain.State) (L : Log) (h : Watched g s L) :
    Shared.Gauss.Four.Ends g ((reply (sparse C) x s).serve logs L) fun v => Watched g v.1.2 v.2 := by
  have cells : Shared.Gauss.Four.Ends g ((reply (sparse C) x s).serve logs L) fun v => Cells v.1.2.tries.mus v.1.2.set :=
    fun v hv => (support_fixed g (leaves_logger _ (reply_cells C x s h.cells) L) v hv).1
  suffices k : Shared.Gauss.Four.Ends g ((reply (sparse C) x s).serve logs L) fun v => (v.1.2.named = none → v.1.2.tries.mus = []) ∧
      ∀ n ∈ v.1.2.named, take 64 (g (v.1.2.pk n.2).encode) ∈ v.1.2.tries.mus → KeyOnly.Met v.2 from
    fun v hv => ⟨cells v hv, (k v hv).1, (k v hv).2⟩
  cases x with
  | hashCall y =>
    intro v hv
    obtain ⟨a, b⟩ := support_fixed g (leaves_logger (P := fun z : Out × Chain.State => z.2 = s) _ (leaves_map _ fun _ => rfl) L) v hv
    rw [a]; exact ⟨h.none, fun n hn e => (h.met n hn e).mono b⟩
  | publish cls rho =>
    simp only [reply]; split_ifs with e
    · exact ends_pure (g := g) (Z := Bytes) ⟨nofun, fun n _ m => by rw [show Attempts.mus _ = [] from h.none e] at m; cases m⟩
    · exact ends_pure (g := g) (Z := Bytes) ⟨h.none, h.met⟩
  | use u =>
    simp only [reply]; split
    · rename_i cls rho e
      rw [map_eq_pure_bind, Up.serve_bind]
      refine ends_bind (sparse_met C g _ (s.pk rho) _ u s.tries s.set L h.cells (h.met (cls, rho) e)) fun v ⟨a, b⟩ => ?_
      obtain ⟨_ | y, L'⟩ := v
      · exact ends_pure (g := g) (Z := Bytes) ⟨h.none, fun n hn m => (h.met n hn m).mono a⟩
      · refine ends_pure (g := g) (Z := Bytes) ⟨fun c => absurd (e.symm.trans c) nofun, fun n hn m => ?_⟩
        obtain rfl : (cls, rho) = n := Option.some.inj (e.symm.trans hn)
        exact b y rfl m
    · exact ends_pure (g := g) (Z := Bytes) ⟨h.none, h.met⟩
theorem fixed_le (B : Inner) (v : Gains) (N : ℕ) (hv : v.Bounds Reduction.Ask.isOra B) (hN : Common.Sends Reduction.Ask.isOra B N) :
    (played C fixedTr).chance B ≤ max 0 (v.search 1 (8 * (C.opens + 600) * (N + 2)) (1 / 2 ^ 512)) := by
  have k := tools.collides _ _ _ _ (played C fixedTr) Reduction.Ask.isOra (fun _ => true) B
  have prof : (played C fixedTr).Profile Reduction.Ask.isOra (fun _ => false) fun _ => 1 := by
    rintro (y | _ | _) s h <;> try cases h
    refine ⟨Hop.lower (Chain.read s.set y), ?_, fun k => ?_⟩
    · change Hop.lower (reply (sparse C) _ _) = _
      simp only [reply, Chain.read]; cases s.set y <;> rfl
    · unfold Chain.read; cases s.set y; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
  have own := (tools.owns _ _ _ _ _ _ _ _ (played C fixedTr) Reduction.Ask.isOra (onSide fun _ => true) B N hN).1 (fun _ => True)
    (8 * (C.opens + 600)) ⟨fun _ => spends_of (Shared.Gauss.Share.calls_lower _ fun _ _ _ _ => trivial) (leaves_true _),
      fun x s _ _ => spends_of (Shared.Gauss.Share.calls_lower _ (Law.calls_mono (calls_reply C x s) (by omega))) (leaves_true _),
      fun o s _ => Shared.Gauss.Share.calls_lower _ (by
        unfold fixedTr KeyOnly.fixedTr; cases s.named; exacts [trivial, Law.calls_map.2 (Law.calls_mono (calls_one _) (by omega))])⟩
  refine k.1.ge.trans (le_trans ?_ ((k.2 v 1 _ prof hv).2 Rare _ (by positivity) (fun y _ => Up.take_mass _) own))
  simp only [Game.logged, played, Game.on, Hop.raise_lower]
  refine last_le₂ _ (fun g (s : Chain.State × Log) => Watched g s.1 s.2) (fun g => ?_) (fun g x s i => ?_)
    (fun o s => Hop.noDraw_map _ (Hop.noDraw_serve (r := logs) (KeyOnly.noDraw_fixedTr _ _) (fun _ _ _ => trivial) _))
    (fun o s => Hop.noDraw_map _ (Hop.noDraw_serve (r := logs) (KeyOnly.noDraw_fixedTr _ _) (fun _ _ _ => trivial) _)) (fun g o s i e => ?_) B
  · refine ends_map (P := fun r => ∃ A t, r.1.2 = .start A t) (fun r hr => (support_fixed g (leaves_logger
      (P := fun y : Mat × Chain.State => ∃ A t, y.2 = .start A t) _ (fun A t => ⟨A, t, rfl⟩) []) r hr).1) fun r ⟨A, t, e⟩ => ?_
    dsimp only; rw [e]; exact ⟨fun x hx => (hx rfl).elim, fun _ => rfl, nofun⟩
  · split_ifs with hx
    · cases x with
      | hashCall y => exact ends_map (P := fun r => r.2 = s.1) (support_fixed g (leaves_map _ fun _ => rfl)) fun r e => by dsimp only; rw [e]; exact i
      | _ => cases hx
    · exact ends_map (reply_met C g x s.1 s.2 i) fun _ i => i
  · erw [Hop.eval_map] at e ⊢
    have e' := @of_decide_eq_true _ (_) e
    refine @decide_eq_true _ (_) ?_
    rw [Hop.eval_logger] at e' ⊢
    simp only [fixedTr, KeyOnly.fixedTr] at e'
    cases hn : s.1.named with
    | none => rw [hn] at e'; cases e'
    | some n =>
      rw [hn] at e'
      exact (i.met n hn (@of_decide_eq_true _ (_) e')).mono (List.subset_append_right ..)

/-! ## The forger -/
def run {β : Type} (last : Many → Chain.State → P β) (p : Prog Reduction.Ask Reduction.Ask.Reply Many) (s : Chain.State) : P β :=
  p.serve (reply (sparse C)) s >>= fun r => last r.1 r.2
theorem solver_run (B : Inner) (i : Mat × Vec 6 Fq) : (solver C).run B i = run C (unwritten C) (B i.1) (.start i.1 i.2) := by
  have e (p : P (Bytes × Sig)) : aside (solver C).ν (Chain.upper p) = p := by
    rw [show (solver C).ν = fun _ => pure () from funext fun e => e.elim]; exact Shared.Gauss.Core.aside_upper p
  rw [← e (run ..)]
  refine congrArg (aside (solver C).ν) ?_
  change (B i.1).serve (solver C).host (.start i.1 i.2) >>= (fun r => (solver C).last r.1 r.2) = Chain.upper (run ..)
  unfold run Chain.upper
  rw [Hop.via_bind, Hop.via_serve]; rfl
theorem played_eq (l) (B : Inner) : (played C l).chance B =
    (avg (unif Mat) fun A => avg keyLaw fun s => odds' (run C l (B A) (.start A (Common.image A s)))).toReal := by
  rw [played, Hop.chance_on]
  refine congrArg _ ((bind_true _ _).trans (congrArg _ (funext fun A => (bind_true _ _).trans ?_)))
  exact Shared.Gauss.Core.avg_map ..
def keyFreeAt (ω : Omega) : Layer Unit IdealSigner.Call.Reply (ℕ × Many) Mat Reduction.Ask.Reply Many :=
  { keyFree C with first := fun A => pure ((), A, ω, none) }
theorem tidy_at (ω : Omega) (B : Caller) (A : Mat) : Tidy' (Names (rhoOf ω)) (fun _ => True) ((keyFreeAt C ω).run B A) := by
  refine tidy_run' (keyFreeAt C ω) (fun s => s.2.1 = ω) (fun _ => rfl) (fun x s e => ?_) (E' := fun _ => True) (fun _ _ _ => trivial)
    (fun _ => tidy_any' _) A
  obtain ⟨A, ω', k⟩ := s
  obtain rfl : ω' = ω := e
  show Tidy' _ _ ((Reduction.keyFree C).host x (A, ω', k))
  rcases x with (y | rho | ⟨rid, w⟩) | cls | ⟨_ | κ, x⟩
  · exact ⟨trivial, fun _ => rfl⟩
  · simp only [Reduction.keyFree]; split_ifs; exacts [rfl, ⟨trivial, fun _ => rfl⟩]
  · exact ⟨trivial, fun _ => rfl⟩
  · cases k <;> rfl
  · rcases k with _ | k
    · cases x <;> first | rfl | exact ⟨trivial, fun _ => rfl⟩
    · cases x with
      | use u => exact ⟨trivial, fun _ => rfl⟩
      | publish =>
        simp only [Reduction.keyFree]; split
        · exact ⟨rfl, fun | some _ => fun _ => rfl | none => rfl⟩
        · rfl
      | _ => exact tidy_map' (KeyOnly.tidy_moves C ..) fun | some _, _ => rfl | none, _ => rfl
  · cases k <;> rfl
theorem reply_names (rho : Key) (A t) (x) (s : Chain.State) (hx : Names rho x) (h : s.A = A ∧ s.T = t ∧ ∀ n ∈ s.named, n.2 = rho) :
    Leaves (fun v => v.2.A = A ∧ v.2.T = t ∧ ∀ n ∈ v.2.named, n.2 = rho) (reply (sparse C) x s) := by
  cases x with
  | hashCall y => exact leaves_map _ fun _ => h
  | publish cls r => simp only [reply]; split_ifs; exacts [⟨h.1, h.2.1, by rintro _ ⟨⟩; exact hx⟩, h]
  | use u =>
    simp only [reply]; split
    · exact leaves_map _ fun | some _ => h | none => h
    · exact h
def won (B : Caller) (A : Mat) (s : Pair) (rho : Key) (ω : Omega) : ℝ≥0∞ :=
  odds' (run C (checks C ⟨rho, A, high (Common.image A s)⟩) ((keyFreeAt C ω).run B A) (.start A (Common.image A s)))
theorem nma_eq (B : Caller) : KeyOnly.nma (forger C B) = (avg (unif Key) fun rho => avg (unif Mat) fun A => avg keyLaw fun s =>
    avg (given (unif Omega) (rhoOf · = rho)) fun ω => won C B A s rho ω).toReal := by
  rw [KeyOnly.nma, KeyOnly.Pr_eq]
  refine congrArg _ ((bind_true _ _).trans ((Up.mean_unif_prod _).trans ?_))
  refine congrArg _ (funext fun rho => congrArg _ (funext fun A => (bind_true _ _).trans (congrArg _ (funext fun s => ?_))))
  refine (bind_true _ _).trans (congrArg _ (funext fun ω => congrArg odds' ?_))
  show (fun b : Prop => decide b) <$> ((solver C).run ((keyFreeAt C ω).run B) (A, Common.image A s) >>= fun f =>
    KeyOnly.accepts call 55 ⟨rho, A, high (Common.image A s)⟩ f.1 f.2) = _
  rw [solver_run]
  simp only [run, checks, LawfulMonad.bind_assoc, _root_.map_bind]
theorem named_le (B : Caller) : (played C (named C)).chance ((keyFree C).run B) ≤ (1 + 1 / 2 ^ 180) * KeyOnly.nma (forger C B) := by
  have k : (0 : ℝ) ≤ 1 + 1 / 2 ^ 180 := by positivity
  have le1 {α : Type} (p : PMF α) {f : α → ℝ≥0∞} (h : ∀ a, f a ≤ 1) : avg p f ≤ 1 := mean_le_one p h
  rw [played_eq, nma_eq, ← ENNReal.toReal_ofReal k, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top
    (le1 _ fun _ => le1 _ fun _ => le1 _ fun _ => le1 _ fun _ => PMF.coe_le_one _ _))) ?_
  have one (A s) : odds' (run C (named C) ((keyFree C).run B A) (.start A (Common.image A s))) ≤
      .ofReal (1 + 1 / 2 ^ 180) * avg (unif Key) fun rho => avg (given (unif Omega) (rhoOf · = rho)) fun ω => won C B A s rho ω := by
    have a : odds' (run C (named C) ((keyFree C).run B A) (.start A (Common.image A s))) =
        avg (unif Omega) fun ω => odds' (run C (named C) ((keyFreeAt C ω).run B A) (.start A (Common.image A s))) := bind_true _ _
    rw [a]
    refine (avg_le_avg fun ω _ => ?_).trans (Seed.mean_le (won C B A s))
    refine (lazy_bound (c := 1) (d := 0) fun g => ?_).trans_eq (by rw [one_mul, add_zero]; rfl)
    rw [one_mul, add_zero, run, fixed_bind, bind_true]
    refine le_of_le_of_eq (avg_le_avg fun r hr => ?_) ((bind_true ..).symm.trans (congrArg (· true) (fixed_bind ..).symm))
    obtain ⟨-, a, b, h⟩ := ends_serve'' (g := g) (Inv := fun u : Chain.State => u.A = A ∧ u.T = Common.image A s ∧ ∀ n ∈ u.named, n.2 = rhoOf ω)
      (fun x u hx h => support_fixed g (reply_names C (rhoOf ω) A (Common.image A s) x u hx h))
      (tidy_at C ω B A) (.start A (Common.image A s)) ⟨rfl, rfl, nofun⟩ r hr
    unfold named
    cases hn : r.2.named with
    | none => exact le_of_eq_of_le (PMF.pure_apply_of_ne _ _ (by decide)) zero_le
    | some n => simp only [Option.elim, Chain.State.pk, a, b, h n hn, le_refl]
  refine (avg_le_avg fun A _ => avg_le_avg fun s _ => one A s).trans_eq ?_
  simp only [Shared.Gauss.Core.avg_mul]
  refine congrArg _ ?_
  exact (congrArg _ (funext fun A => KeyOnly.avg_swap keyLaw (unif Key) _)).trans (KeyOnly.avg_swap (unif Mat) (unif Key) _)
theorem ends : Ends := fun C B v M hv hM => (split_end C _).trans (add_le_add (named_le C B) (fixed_le C _ v M hv hM))
end MoulinMajority.Strong.Spare
