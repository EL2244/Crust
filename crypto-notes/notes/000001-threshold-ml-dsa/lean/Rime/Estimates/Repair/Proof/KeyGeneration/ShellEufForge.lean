import Common.Hops.Proof.On
import Common.Hops.Proof.Table
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellEufCount
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellEufSeed
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Shell
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {G : Setting} {T : Signer G} {α β : Type} {w : ℕ} {C' : PieceSet G} {ld : Party G}

abbrev law (T : Signer G) : (z : Ora T ⊕ Cell G) → PMF (Below T z) := laws Ora.law Cell.law
abbrev Asked (G : Setting) := List (HonestParty G × Signed)
def signs (x : HonestParty G → Key) (c : Sg G) : Option G.W.identity.Sig := G.W.identity.sign (G.W.identity.gen (x c.1)).2 c.2.1.1 c.2.1.2 c.2.2
def after (x : HonestParty G → Key) (c : Sg G) (L : Asked G) : Asked G := if (signs x c).isSome then (c.1, c.2.1) :: L else L
def keyed (x : HonestParty G → Key) : (c : Sg G ⊕ Ora T ⊕ Cell G) → Low T (Two (Signing G.W.identity (HonestParty G)) (Below T) c)
  | .inl c => pure (signs x c) | .inr z => call z
def track (x : HonestParty G → Key) : (c : Sg G ⊕ Ora T ⊕ Cell G) → Asked G → Low T (Two (Signing G.W.identity (HonestParty G)) (Below T) c × Asked G)
  | .inl c, L => pure (signs x c, after x c L) | .inr z, L => .ask z fun v => .ret (v, L)
def whole (A : Attacker T) (y : (Party G → Option G.W.identity.VK) × Now T) : Full T (Option (Forged G)) :=
  (A y.1).serve serve y.2 >>= fun r => low (found r.1 r.2)
def preset (x : HonestParty G → Key) : Tab (Below T)
  | .inr (.seed i .host) => if h : Honest i then some (x ⟨i, h⟩) else none
  | _ => none
theorem whole_host (fit : Fit T C' ld w) (A : Attacker T) (y) : Law.Calls hostCell (whole A y) 0 := by
  have (p : Prog (Call T) Call.Reply (Forgery G)) (s : Now T) : Law.Calls hostCell (p.serve serve s) 0 := by
    induction p generalizing s with
    | ret a => trivial
    | draw q k ih => exact fun b _ => ih b s
    | ask x k ih => exact calls_add (m := 0) (cnt_serve fit x s).2 fun r => ih r.1 r.2
  exact calls_add (m := 0) (this ..) fun r => (cnt_found ..).2
theorem off_host (x : HonestParty G → Key) (p : Full T Bool) (h : Law.Calls hostCell p 0) (U U' : Tab (Below T))
    (yes : ∀ i : HonestParty G, U (.inr (.seed i .host)) = some (x i)) (off : ∀ z, hostCell (G := G) (.inr z) = false → U z = U' z) :
    lazy (law T) (p.via signer) U true ≤ lazy (law T) (p.via (keyed x)) U' true := by
  induction p generalizing U U' with
  | ret a => exact le_rfl
  | draw q k ih => exact (bind_true ..).trans_le ((avg_le_avg fun b hb => ih b (h b hb) U U' yes off).trans_eq (bind_true ..).symm)
  | ask c k ih =>
    rcases c with c | z
    · refine (congrArg (· true) (lazy_ask_some (ν := law T) (z := .inr (.seed c.1 .host)) _ (yes c.1))).trans_le ?_
      exact ih _ (h.2 _) U U' yes off
    · have s : hostCell (G := G) (.inr z) = false := by simpa using h.1
      have h' r : Law.Calls hostCell (k r) 0 := by simpa using h.2 r
      change lazy _ (.ask z fun v => (k v).via signer) U true ≤ lazy _ (.ask z fun v => (k v).via (keyed x)) U' true
      cases e : U z with
      | some v => rw [lazy_ask_some _ e, lazy_ask_some _ ((off z s).symm.trans e)]; exact ih v (h' v) U U' yes off
      | none =>
        rw [lazy_ask_none _ e, lazy_ask_none _ ((off z s).symm.trans e), bind_true, bind_true]
        refine avg_le_avg fun v _ => ih v (h' v) _ _ (fun i => ?_) fun y t => ?_
        · rw [Moment.upd_ne (by rintro rfl; cases s), yes]
        · by_cases c : y = z
          · subst c; rw [Moment.upd_self, Moment.upd_self]
          · rw [Moment.upd_ne c, Moment.upd_ne c, off y t]
theorem lazy_each {n : ℕ} (U : Tab (Below T)) (p : Fin n → Low T α) (v : Fin n → α)
    (h : ∀ i (k : α → Low T Bool), lazy (law T) (p i >>= k) U = lazy (law T) (k (v i)) U) (k : (Fin n → α) → Low T Bool) :
    lazy (law T) (each n p >>= k) U = lazy (law T) (k v) U := by
  induction n with
  | zero => exact congrArg (fun u => lazy (law T) (k u) U) (funext fun i => i.elim0)
  | succ n ih =>
    simp only [each, LawfulMonad.bind_assoc, pure_bind]
    rw [h 0, ih (fun i => p i.succ) (fun i => v i.succ) fun i => h i.succ]
    exact congrArg (fun u => lazy (law T) (k u) U) (Fin.cons_self_tail v)
theorem lazy_opening (x : HonestParty G → Key) (k : _ → Low T Bool) :
    lazy (law T) (opening T >>= k) (preset x) = lazy (law T) (k (begin fun i => (G.W.identity.gen (x i)).1)) (preset x) := by
  rw [opening, map_eq_pure_bind, LawfulMonad.bind_assoc,
    lazy_each _ _ (fun i => if h : Honest i then x ⟨i, h⟩ else 0) fun i k => ?_, pure_bind]
  · congr 3; funext i; simp only [dif_pos i.2]
  · split_ifs with h
    · exact lazy_ask_some (ν := law T) (z := .inr (.seed i .host)) _ (dif_pos h)
    · rfl
theorem track_keyed (x : HonestParty G → Key) (p : Full T α) (L : Asked G) : Prod.fst <$> p.serve (track x) L = p.via (keyed x) := by
  induction p generalizing L with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b L)
  | ask c k ih =>
    rcases c with c | z
    · exact ih _ _
    · exact congrArg (Prog.ask z) (funext fun v => ih v L)
theorem low_track (x : HonestParty G → Key) (p : Low T α) (L : Asked G) : (low p).serve (track x) L = (·, L) <$> p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask z k ih => exact congrArg (Prog.ask z) (funext ih)
def Wins (x : HonestParty G → Key) (f : Forged G) (L : Asked G) : Prop :=
  G.W.identity.verify (G.W.identity.gen (x f.1)).1 f.2.1.1 f.2.1.2 f.2.2 ∧ (f.1, f.2.1) ∉ L
def Holds (x : HonestParty G → Key) (s : Now T) (L : Asked G) : Prop := (∀ i : HonestParty G, s.1.vk i = some (G.W.identity.gen (x i)).1) ∧
  (∀ y ∈ L, (y.1.1, y.2) ∈ s.2.signed) ∧ ∀ f ∈ s.2.forged, Wins x f L
theorem spot_wins {x : HonestParty G → Key} {s : Now T} {L} (h : Holds x s L) {l} {f} (e : spot s l = some f) : Wins x f L := by
  have := List.find?_some e
  simp only [h.1, Option.mem_def, Option.some.injEq, exists_eq_left', decide_eq_true_eq] at this
  exact ⟨this.1, fun c => this.2 (h.2.1 _ c)⟩
theorem job_track (x : HonestParty G → Key) (vk i) (j : Option (Job G.W.identity β)) (L : Asked G) :
    Leaves (fun r => ∀ y ∈ r.2, y ∈ L ∨ (y.1.1, y.2) ∈ r.1.2) ((Job.run (T := T) vk i j).serve (track x) L) := by
  rcases j with _ | b | ⟨c, m, rnd, k⟩
  · exact fun _ => .inl
  · exact fun _ => .inl
  · simp only [Job.run]
    split_ifs with h
    · change ∀ y ∈ after x _ L, y ∈ L ∨ _ ∈ (signs x _).toList.map _
      unfold after
      cases signs x (⟨i, h⟩, (context c, m.bytes), rnd) <;> simp +contextual [or_imp]
    · exact fun _ => .inl
theorem serve_then {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (p : Prog Q R α)
    (f : α → Prog Q R β) (s : σ) : (p >>= f).serve h s = p.serve h s >>= fun r => (f r.1).serve h r.2 := Law.serve_bind ..
theorem serve_holds (x : HonestParty G → Key) (c : Call T) (s : Now T) (L) (h : Holds x s L) :
    Leaves (fun r => Holds x r.1.2 r.2) ((serve c s).serve (track x) L) := by
  have re (t : Now T) (h : Holds x t L) : Leaves (fun r => Holds x r.1.2 r.2) (((·, t) <$> refused c).serve (track x) L) := by
    cases c <;> first | exact h | exact fun _ => h
  unfold serve
  split_ifs with o
  · exact re s h
  have nf : s.2.forged = none := by simpa using (not_or.1 o).2
  rw [serve_then, low_track]
  refine leaves_bind (leaves_map (P := fun r => r.2 = L) _ fun _ => rfl) ?_
  rintro ⟨l, L'⟩ e; obtain rfl : L = L' := e.symm
  dsimp only
  split
  · rename_i f e; exact re _ ⟨h.1, h.2.1, fun _ e' => by cases e'; exact spot_wins h e⟩
  have plain (f : c.Reply × State T → Ghost G) (e : ∀ r, (f r).forged = none ∧ (f r).signed = s.2.signed) :
      Leaves (fun r => Holds x r.1.2 r.2) (((fun r => (r.1, r.2, f r)) <$> low (answer₁ c s.1)).serve (track x) L) := by
    rw [← low_map, low_track]
    rw [Functor.map_map]
    refine leaves_bind (leaves_via _ (answer_steady c s.1)) fun r t => show Holds x (r.2, f r) L from ?_
    exact ⟨fun i => (congrFun t.2.1 _).trans (h.1 i), (e r).2 ▸ h.2.1, by simp [(e r).1]⟩
  have grow {l} {L' : Asked G} (t : ∀ y ∈ L', y ∈ L ∨ (y.1.1, y.2) ∈ l) : ∀ y ∈ L', (y.1.1, y.2) ∈ l ++ s.2.signed := fun y hy =>
    List.mem_append.2 ((t y hy).symm.imp id (h.2.1 y))
  cases c with
  | ora z => exact plain _ fun _ => ⟨nf, rfl⟩
  | name p => exact plain _ fun _ => ⟨nf, rfl⟩
  | start i => exact plain _ fun r => by split <;> exact ⟨nf, rfl⟩
  | recover i r => exact plain _ fun _ => ⟨nf, rfl⟩
  | request n l x => exact plain _ fun _ => ⟨nf, rfl⟩
  | spare n o q => exact plain _ fun _ => ⟨nf, rfl⟩
  | adopt r q l => exact plain _ fun _ => ⟨nf, rfl⟩
  | step m r =>
    simp only [work']; split
    · rw [serve_then, as, low_track]
      refine leaves_bind (leaves_map (P := fun r => r.2 = L) _ fun _ => rfl) ?_
      rintro ⟨j, L'⟩ e; obtain rfl : L = L' := e.symm
      rw [serve_then]
      refine leaves_bind (job_track ..) fun o t => ?_
      rw [serve_then]
      refine leaves_bind (P := fun r => r.2 = o.2) ?_ fun y e => ⟨h.1, e ▸ grow t, by simp [nf]⟩
      cases o.1.1
      · rw [Option.elim_none, as, low_track]; exact leaves_map _ fun _ => rfl
      · exact rfl
    · exact h
  | away i y =>
    simp only [work']; split_ifs
    · rw [serve_then, as, low_track]
      refine leaves_bind (leaves_map (P := fun r => r.2 = L) _ fun _ => rfl) ?_
      rintro ⟨j, L'⟩ e; obtain rfl : L = L' := e.symm
      rw [serve_then]
      exact leaves_bind (job_track ..) fun o t => ⟨h.1, grow t, by simp [nf]⟩
    · exact h
theorem whole_wins (x : HonestParty G → Key) (A : Attacker T) :
    Leaves (fun r => ∀ f ∈ r.1, Wins x f r.2) ((whole A (begin fun i => (G.W.identity.gen (x i)).1)).serve (track x) []) := by
  have run (p : Prog (Call T) Call.Reply (Forgery G)) (s : Now T) (L) (h : Holds x s L) :
      Leaves (fun r => Holds x r.1.2 r.2) ((p.serve serve s).serve (track x) L) := by
    induction p generalizing s L with
    | ret a => exact h
    | draw q k ih => exact fun b => ih b s L h
    | ask c k ih => exact (serve_then ..) ▸ leaves_bind (serve_holds x c s L h) fun r t => ih r.1.1 r.1.2 r.2 t
  rw [whole, serve_then]
  refine leaves_bind (run _ _ _ ⟨fun i => dif_pos i.2, by simp, by simp [begin]⟩) fun r t => ?_
  rw [low_track, found]
  cases e : r.1.2.2.forged with
  | none => exact leaves_bind (leaves_map (P := fun o => ∀ f ∈ o, Wins x f r.2) _ fun _ _ e => spot_wins t e) fun _ t => t
  | some f => exact fun _ e' => by cases e'; exact t.2.2 f e
theorem lazy_forging (x : HonestParty G → Key) (p : Full T α) (φ : α × (HonestParty G → Key) × Asked G → Bool) (U : Tab (Below T)) (L : Asked G) :
    lazy (Z := Empty) (V := Nothing) (fun e => e.elim) ((Prod.fst <$> p.serve (keeps (law T)) U).serve
      (fun c (s : (HonestParty G → Key) × Asked G) => pure (signs s.1 c, s.1, after s.1 c s.2)) (x, L) >>= fun r => pure (φ r)) (fun _ => none) =
    lazy (law T) (p.serve (track x) L >>= fun r => pure (φ (r.1, x, r.2))) U := by
  induction p generalizing U L with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b U L)
  | ask c k ih =>
    rcases c with c | z
    · exact ih _ U _
    · change lazy _ ((Prod.fst <$> (keeps (law T) (.inr z) U).bind _).serve _ _ >>= _) _ = lazy _ (.ask z _) U
      cases e : U z with
      | some v => rw [lazy_ask_some _ e]; simp only [keeps, e]; exact ih v U L
      | none => rw [lazy_ask_none _ e]; simp only [keeps, e]; exact congrArg (PMF.bind _) (funext fun v => ih v _ L)
theorem lazy_sample {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (q : PMF α) (f : α → Prog Z V β) (U : Tab V) :
    lazy ν (sample q >>= f) U = q.bind fun a => lazy ν (f a) U := rfl
theorem avg_unif (i i' : Fintype α) (j j' : Nonempty α) {F F' : α → ℝ≥0∞} (h : ∀ a, F a ≤ F' a) :
    avg (@unif α i j) F ≤ avg (@unif α i' j') F' := by
  obtain rfl := Subsingleton.elim i i'; exact avg_le_avg fun a _ => h a
theorem forged_le (fit : Fit T C' ld w) (c : Win) (A : Attacker T) :
    (noted T c fun e _ => e.forged).chance A ≤ (forging (HonestParty G) G.W.identity).chance ((toEuf T).run A) := by
  have := countable_below fit.count
  refine (on_le (law T) (f' := opening T) (h' := fun x s => (serve x s).via signer) (l' := fun f s => (·.isSome) <$> found f s)
    (fun _ s t => s = t) (fun g F F' h => avg_le_avg fun y _ => h _ _ _ rfl) (fun g x s t F F' e h => ?_) (fun g a s t e => ?_) A).trans ?_
  · subst e; exact avg_le_avg fun y _ => h _ _ _ rfl
  · subst e
    obtain ⟨y, k, -, e, e'⟩ := fixed_ending g c a s
    rw [fixed_map, fixed_map, e, e', PMF.map_comp, map_true, map_true, avg_pure, ← avg_const (fixed g _) (indB y.isSome)]
    exact avg_le_avg fun b _ => by simp
  rw [forging, chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  have e : play (opening T) (fun x s => (serve x s).via signer) (fun f s => (·.isSome) <$> found f s) A =
      opening T >>= fun y => ((·.isSome) <$> whole A y).via signer := by
    simp only [play, whole, Hop.via_bind, Hop.via_serve, low_signer, map_eq_pure_bind, LawfulMonad.bind_assoc, Hop.via_pure]
  rw [e, ← Moment.fill_all (ν := law T) (e := fun i : HonestParty G => .inr (.seed i .host)) (T := fun _ => none)
    (fun a b h => Subtype.ext (by simpa using h)) (fun _ => rfl) (fun _ => rfl) preset (fun x i => dif_pos i.2) fun x z h => ?_]
  · rw [play, map_eq_pure_bind, LawfulMonad.bind_assoc, bind_true, lazy_sample, bind_true]
    refine avg_unif (α := HonestParty G → Key) _ _ _ _ fun x => ?_
    rw [lazy_opening]
    refine (off_host x _ (calls_add (m := 0) (whole_host fit A _) fun _ => calls_pure _) _ (fun _ => none) (fun i => dif_pos i.2) fun z h => ?_).trans ?_
    · unfold preset; split
      · cases h
      · rfl
    refine le_trans ?_ (congrArg (· true) (lazy_forging x (whole A (begin fun i => (G.W.identity.gen (x i)).1)) _ (fun _ => none) [])).ge
    rw [← map_eq_pure_bind, Hop.via_map, ← track_keyed x _ [], Functor.map_map]
    refine lazy_le' _ _ _ fun g => ?_
    rw [fixed_map, fixed_bind, map_true, bind_true]
    refine avg_le_avg fun r hr => ?_
    have := leaves_fixed g (whole_wins x A) r hr
    rcases r with ⟨_ | f, L⟩
    · simp [indB]
    · simp [indB, fixed_pure, (this f rfl).1, (this f rfl).2]
  · unfold preset; split
    · split_ifs with c
      · exact (h ⟨_, c⟩ rfl).elim
      · rfl
    · rfl
end Rime.Estimates.Repair.Still.Keygen.Shell
