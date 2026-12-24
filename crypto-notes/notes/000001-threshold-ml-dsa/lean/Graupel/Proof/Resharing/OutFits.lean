import Graupel.Proof.Resharing.OutOwes
open Common.Hop
/-! # Graupel across resharing: the stores fit unless a hash or a string repeats -/
noncomputable section
namespace Graupel.Reshare.Out
open Classical Function Common Common.Threshold Graupel.Proof.Hops.Tool
open Common (Tab avg avg_pure lazy_map laws right)
open Common.Hop (play val raise)
open Common (Nothing Layer Game)
open Common (via_call via_sample via_ite via_self)
open Graupel.Proof.Text (via_twice serve_via serve_kept serve_then serve_map map_twice map_done map_then then_map then_assoc pure_then lazy_of_fixed leaves_then leaves_via)
open Graupel.Out (leaves_fixed leaves_mono play_le avg_serve serve_onto)
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {CT Z α : Type} {V : Z → Type}

/-! ## What a call writes -/
/-- The receiver of the capsule that waits in the run r of s for the participant k. -/
def dest (v : Vault L CT) (s : Seat L) (r : ℕ) (k : Number) : Option (Seat L) := ((v.ring s).sent r k).map (·.2.2)
def Fewer (v v' : Vault L CT) : Prop := ∀ s r k d, dest v' s r k = some d → dest v s r k = some d
def Wrote (s : Seat L) (x : KeyCall L kem.CT) (t t' : Lasting L kem) : Prop := match x with
  | .send r me fresh k tid d => t'.2.ends = t.2.ends ∧ t'.2.coins = .capsule me fresh k tid :: t.2.coins ∧
      ∀ s' r' k', dest t'.2 s' r' k' = if s' = s ∧ r' = r ∧ k' = k then some d else dest t.2 s' r' k'
  | .link r me k tid _ => t'.2.coins = t.2.coins ∧ Fewer t.2 t'.2 ∧
      (t'.2.ends = t.2.ends ∨ ∃ d, dest t.2 s r k = some d ∧ t'.2.ends = ((tid, me), s) :: ((tid, k), d) :: t.2.ends)
  | _ => t'.2.coins = t.2.coins ∧ Fewer t.2 t'.2 ∧ t'.2.ends = t.2.ends
theorem dest_put {v v' : Vault L CT} {s g r k y} (e : v'.ring = update v.ring s g) (sent : g.sent = put (v.ring s).sent r k y) (s' r' k') :
    dest v' s' r' k' = if s' = s ∧ r' = r ∧ k' = k then y.map (·.2.2) else dest v s' r' k' := by
  unfold dest
  rw [e]
  by_cases a : s' = s
  · subst a
    rw [update_self, sent, put]
    by_cases b : r' = r
    · subst b; by_cases c : k' = k <;> simp [c]
    · simp [b]
  · simp [a]
theorem vault_wrote (F : Prims E L kem.CT) (C level strict) (m : Means L kem V) (s x k v) :
    Leaves (fun y => Wrote s x (k, v) (k, y.2)) (vault F C level strict m (s, x) v) := by
  have same : Fewer v v := fun _ _ _ _ => id
  cases x <;> simp only [vault]
  case send => exact leaves_map _ fun _ => ⟨rfl, rfl, fun _ _ _ => (dest_put rfl rfl ..).trans rfl⟩
  case link r me k tid got =>
    cases e : ((v.ring s).sent r k).filter fun _ => s ∉ C
    · exact ⟨rfl, same, .inl rfl⟩
    · refine leaves_map _ fun _ => ⟨rfl, fun a b c d h => ?_, .inr ⟨_, ?_, rfl⟩⟩
      · rw [dest_put rfl rfl] at h; split_ifs at h
        · cases h
        · exact h
      · rw [dest, (Option.filter_eq_some_iff.1 e).1]; rfl
  case test => split_ifs; exacts [⟨rfl, same, rfl⟩, leaves_map _ fun _ => ⟨rfl, same, rfl⟩]
  case keep =>
    refine leaves_map _ fun _ => ⟨rfl, fun a b c d h => ?_, rfl⟩
    by_cases e : a = s
    · subst e; simpa only [dest, update_self] using h
    · simpa only [dest, update_of_ne e] using h
  all_goals exact leaves_map _ fun _ => ⟨rfl, same, rfl⟩

/-! ## The invariant -/
variable (F : Prims E L kem.CT) (C : Finset (Seat L)) (moment : Moment)
def Ends (u : Trace E L × Lasting L kem) : Prop := ∀ e ∈ u.2.2.ends, ∃ q, Names F u.1 q e.1.1 ∧ e.2 = q.seat e.1.2
def Coins (P : Seed → Number → Prop) (v : Vault L CT) : Prop :=
  v.coins.Nodup ∧ ∀ x ∈ v.coins, ∃ me f k tid, x = .capsule me f k tid ∧ P f k
def Sent (v : Vault L CT) (i : Seat L) (r : ℕ) (q : Request L) (me k : Number) : Prop :=
  q.Keyed me k → ∀ d, dest v i r k = some d → d = q.seat k
def Firm (w : Players F × Lasting L kem) : Prop := (Tidy C w.1 ∧ ∀ i, Titled F w.1.trace (w.1.core i).names) ∧ Ends F (w.1.trace, w.2) ∧
  (∀ i r o tid n, (w.1.core i).runs r = .greeted o tid n →
    Names F w.1.trace o.q tid ∧ o.q.seat o.me = i ∧ ∀ k, Sent w.2.2 i r o.q o.me k) ∧
  ∃ W : Finset Seed, Coins (fun f _ => f ∈ W) w.2.2 ∧ W.card ≤ requests w.1.log
/-- The state u within a step from u₀, where only the places that A marks may have new capsules. -/
structure Mid (P : Seed → Number → Prop) (A : Seat L → ℕ → Prop) (u₀ u : Trace E L × Lasting L kem) : Prop where
  (grow : u₀.1.runs ⊆ u.1.runs) (ends : Ends F u) (coins : Coins P u.2.2)
  fewer : ∀ s r k d, ¬ A s r → dest u.2.2 s r k = some d → dest u₀.2.2 s r k = some d
variable {F C moment} {P : Seed → Number → Prop} {A : Seat L → ℕ → Prop} {u₀ u : Trace E L × Lasting L kem}
theorem Firm.fits {w : Players F × Lasting L kem} (h : Firm F C w) (once : w.2.2.kept.Nodup)
    (apart : Apart F w.1.trace) : w.2.2.Fits := by
  obtain ⟨-, ends, -, W, coins, -⟩ := h
  refine ⟨coins.1, fun a m b m' e => ?_, once⟩
  obtain ⟨q, n, s⟩ := ends a m; obtain ⟨q', n', s'⟩ := ends b m'
  cases n.inj apart (e ▸ n')
  rw [s, s', e]
theorem Mid.grown (h : Mid F P A u₀ u) {l : Trace E L} {t : Lasting L kem} (sub : u.1.runs ⊆ l.runs) (coins : t.2.coins = u.2.2.coins)
    (fewer : Fewer u.2.2 t.2) (ends : ∀ e ∈ t.2.ends, e ∈ u.2.2.ends ∨ ∃ q, Names F u.1 q e.1.1 ∧ e.2 = q.seat e.1.2) :
    Mid F P A u₀ (l, t) :=
  ⟨fun _ m => sub (h.grow m), fun e m => let ⟨q, a, b⟩ := (ends e m).elim (h.ends e) id; ⟨q, a.mono sub, b⟩,
    by unfold Coins; rw [coins]; exact h.coins, fun s r k d a e => h.fewer s r k d a (fewer s r k d e)⟩
theorem drawn_grows (l : Trace E L) (x : KeyCall L CT) (y) : l.runs ⊆ (drawn l x y).runs := by
  unfold drawn; split; exacts [List.subset_cons_self .., List.Subset.refl _]
theorem hashed_grows (l : Trace E L) (x) : l.runs ⊆ (hashed l x).runs := by
  cases x; exacts [List.Subset.refl _, List.subset_cons_self ..]
theorem Mid.hashed (h : Mid F P A u₀ u) (x) : Mid F P A u₀ (Out.hashed u.1 x, u.2) :=
  h.grown (hashed_grows ..) rfl (fun _ _ _ _ => id) fun _ => .inl
def writes : Ask E L CT → Bool | .key (.send ..) | .key (.link ..) => true | _ => false
theorem mid_quiet {m : Ask E L kem.CT → Bool} (le : ∀ x, m x = false → writes x = false) {p : Steps E L kem.CT α} {i}
    (q : Law.Calls m p 0) (s : Mid F P A u₀ u) : Runs F (Wrote i) p u fun _ => Mid F P A u₀ :=
  runs_quiet q (fun x u _ s => s.hashed x) (fun x u y t e s n => by
    have := le _ e
    cases x <;> first | exact s.grown (drawn_grows ..) n.1 n.2.1 fun _ m => .inl (n.2.2 ▸ m) | cases this) s
theorem Firm.after {w : Players F × Lasting L kem} (h : Firm F C w) {i r x y} (ok : Allowed F w.1.log i r x)
    (kept : Kept (w.1.core i) r x y.1) {W : Finset Seed} (mid : Mid F (fun f _ => f ∈ W) A (w.1.trace, w.2) y.2)
    (here : ∀ s a, A s a → s = i ∧ a = r) (few : W.card ≤ requests (next F w i r x y).1.log)
    (now : ∀ o tid n, y.1.2.runs r = .greeted o tid n → (w.1.core i).runs r = .greeted o tid n ∧ ¬ A i r ∨
      Names F y.2.1 o.q tid ∧ o.q.seat o.me = i ∧ ∀ k, Sent y.2.2.2 i r o.q o.me k) : Firm F C (next F w i r x y) := by
  refine ⟨⟨h.1.1.after ok kept _, fun j => ?_⟩, mid.ends, fun j a o tid n e => ?_, W, mid.coins, few⟩
  · show Titled F y.2.1 (update w.1.core i y.1.2 j).names
    by_cases e : j = i
    · subst e; rw [update_self, kept.names]; exact (h.1.2 j).mono mid.grow
    · rw [update_of_ne e]; exact (h.1.2 j).mono mid.grow
  have old (e : (w.1.core j).runs a = .greeted o tid n) (no : ¬ A j a) :
      Names F y.2.1 o.q tid ∧ o.q.seat o.me = j ∧ ∀ k, Sent y.2.2.2 j a o.q o.me k :=
    let ⟨b, c, d⟩ := h.2.2.1 j a o tid n e
    ⟨b.mono mid.grow, c, fun k key s z => d k key s (mid.fewer _ _ _ _ no z)⟩
  rcases greeted_after kept e with e | ⟨rfl, rfl, e⟩
  · exact old e.1 fun b => e.2 (Prod.ext (here _ _ b).1 (here _ _ b).2)
  · exact (now _ _ _ e).elim (fun b => old b.1 b.2) id
theorem firm_step (G : (z : Z) → V z) {ora} {box : Box L kem.CT V (Lasting L kem)}
    (hb : ∀ s x t, ∀ y ∈ (fixed G (box (s, x) t)).support, Wrote s x t y.2) (w : Players F × Lasting L kem) (i r x)
    (good : Firm F C w) (ok : Allowed F w.1.log i r x) :
    Rare (fixed G (stepping F ora box w i r x)) (fun y => Firm F C (next F w i r x y))
      (fun y => requests (next F w i r x y).1.log) (requests w.1.log) (2 ^ 32) (2 ^ 384)⁻¹ := by
  have ⟨⟨tidy, titled⟩, ends, waits, W, coins, few⟩ := good
  have kept := step_kept (w.1.core i) r x
  have start (A) : Mid F (fun f _ => f ∈ W) A (w.1.trace, w.2) (w.1.trace, w.2) := ⟨List.Subset.refl _, ends, coins, fun _ _ _ _ _ => id⟩
  rcases step_kinds (w.1.core i) r x with ⟨q, still⟩ | ⟨q, me, ⟨g, new, aux, rfl⟩, seat, e⟩ | ⟨o, tid, n, u, caps, now, full, e⟩
  · refine .inl fun y m => ?_
    obtain ⟨⟨a, b⟩, d⟩ := (((mid_quiet (by rintro (_ | _ | (_ | _ | _ | _ | _ | _ | _ | _)) <;> simp [loud, writes]) q
      (start fun _ _ => False)).leaves kept).leaves still).support G (hb i) y m
    exact ⟨good.after ok b a nofun (few.trans (requests_le ..)) fun _ _ _ h => .inl ⟨d _ _ _ h, id⟩, requests_le ..⟩
  · refine .inr ⟨fun y _ => ⟨(requests_start ..).ge, (requests_add ..).trans_le ok.2.1.2.2⟩, ?_⟩
    rw [e, greet_eq] at kept
    unfold stepping
    rw [e, greet_eq]
    refine (Hyb.avg_bind' ..).trans_le ((misses W (fun _ => Hyb.avg_le_one _ fun _ => fails_le _) fun σ new => ?_).trans ?_)
    swap; rw [card_bytes]; exact mul_le_mul_left (Nat.cast_le.2 few) _
    let tid := F.hash (.inr (q.task (w.1.core i).names))
    let I (m : ℕ) (u : Trace E L × Lasting L kem) := Mid F (fun f k => f ∈ W ∨ f = σ ∧ k.val < m) (fun s a => s = i ∧ a = r)
      (w.1.trace, w.2) u ∧ Names F u.1 q tid ∧ ∀ k : Number, k.val < m → Sent u.2.2 i r q me k
    have runs : Runs F (Wrote i) (digestOf (q.task (w.1.core i).names) >>= fun tid => keys (.draw me σ .nonce tid) >>= fun nonce =>
        greeting (w.1.core i) r q me σ tid nonce) (w.1.trace, w.2) fun y u => I 256 u ∧ ∃ n, y.2.runs r = .greeted ⟨q, me, σ⟩ tid n := by
      refine runs_hash (runs_key fun n t wrote => Runs.map (runs_each I (fun k u ⟨a, b, c⟩ => runs_ite (fun key => ?_) fun key => ?_) ?_)
        fun _ _ h => ⟨h, n, update_self ..⟩)
      · refine Runs.map (P := fun _ => I (k.val + 1)) (fun y t ⟨d, f, z⟩ => ⟨⟨a.grow, fun e m => a.ends e (d ▸ m), ?_,
          fun s r' k' d no h => a.fewer s r' k' d no ?_⟩, b, fun j lt key s h => ?_⟩) fun _ _ => id
        · unfold Coins; rw [f]
          refine ⟨List.nodup_cons.2 ⟨fun m => ?_, a.coins.1⟩, fun x m => ?_⟩
          · obtain ⟨_, _, _, _, ⟨⟩, h | h⟩ := a.coins.2 _ m
            exacts [new h, lt_irrefl _ h.2]
          · rcases List.mem_cons.1 m with rfl | m
            · exact ⟨_, _, _, _, rfl, .inr ⟨rfl, Nat.lt_succ_self _⟩⟩
            · obtain ⟨_, _, _, _, e, h⟩ := a.coins.2 _ m
              exact ⟨_, _, _, _, e, h.imp id fun h => ⟨h.1, Nat.lt_succ_of_lt h.2⟩⟩
        · rwa [z, if_neg fun h => no ⟨h.1, h.2.1⟩] at h
        · rw [z] at h
          split_ifs at h with e
          · cases h; rw [e.2.2]
          · exact c j (lt_of_le_of_ne (Nat.le_of_lt_succ lt) fun h => e ⟨rfl, rfl, Fin.ext h⟩) key s h
      · refine ⟨⟨a.grow, a.ends, ⟨a.coins.1, fun x m => ?_⟩, a.fewer⟩, b, fun j lt key' => ?_⟩
        · obtain ⟨_, _, _, _, e, h⟩ := a.coins.2 _ m
          exact ⟨_, _, _, _, e, h.imp id fun h => ⟨h.1, Nat.lt_succ_of_lt h.2⟩⟩
        · exact c j (lt_of_le_of_ne (Nat.le_of_lt_succ lt) fun h => key (Fin.ext h ▸ key')) key'
      · have := ((start fun s a => s = i ∧ a = r).hashed (.inr (q.task (w.1.core i).names))).grown
          (drawn_grows _ (KeyCall.draw (CT := kem.CT) me σ .nonce tid) n) wrote.1 wrote.2.1 fun _ m => .inl (wrote.2.2 ▸ m)
        refine ⟨⟨this.grow, this.ends, ⟨this.coins.1, fun x m => ?_⟩, this.fewer⟩,
          ⟨_, (titled i).mono this.grow, List.mem_cons_of_mem _ (List.mem_cons_self ..), rfl⟩, nofun⟩
        obtain ⟨_, _, _, _, e, h⟩ := this.coins.2 _ m
        exact ⟨_, _, _, _, e, .inl h⟩
    refine fails_none fun y m => ?_
    obtain ⟨⟨⟨a, b, c⟩, n, d⟩, k⟩ := (runs.leaves (kept σ)).support G (hb i) y m
    refine good.after ok k (W := insert σ W) ⟨a.grow, a.ends, ⟨a.coins.1, fun x m => ?_⟩, a.fewer⟩ (fun _ _ => id)
      (((Finset.card_insert_le ..).trans (Nat.succ_le_succ few)).trans_eq (requests_start ..).symm) fun o tid' n' h => .inr ?_
    · obtain ⟨_, _, _, _, e, h⟩ := a.coins.2 _ m
      exact ⟨_, _, _, _, e, Finset.mem_insert.2 (h.symm.imp (·.1) id)⟩
    · rw [d] at h; cases h
      exact ⟨b, seat.trans (tidy.seat i), fun k => c k k.2⟩
  · refine .inl fun y m => ?_
    obtain ⟨names, seat, sent⟩ := waits _ _ _ _ _ now
    have runs : Runs F (Wrote i) ((w.1.core i).step r x) (w.1.trace, w.2) fun y u' =>
        Mid F (fun f _ => f ∈ W) (fun _ _ => False) (w.1.trace, w.2) u' ∧ ∃ rid, y.2.runs r = .joined o rid := by
      rw [e, joining_eq]
      refine runs_hash (Runs.mono (Runs.leaves (Runs.bind (runs_each (fun _ => Mid F (fun f _ => f ∈ W) (fun _ _ => False)
        (w.1.trace, w.2)) (fun k u' a => ?_) ((start _).hashed _)) fun _ _ a => Runs.map (mid_quiet (m := loud) (by
          rintro (_ | _ | (_ | _ | _ | _ | _ | _ | _ | _)) <;> simp [loud, writes]) (quiet_tags ..) a) fun _ _ => id)
        (linking_joined ..)) fun _ _ h => ⟨h.1, _, h.2⟩)
      cases z : caps k with
      | none => exact a
      | some got =>
        rintro y t ⟨b, c, d⟩
        refine a.grown (List.Subset.refl _) b c fun e m => ?_
        rcases d with d | ⟨s, z', d⟩ <;> rw [d] at m
        · exact .inl m
        have names' : Names F u'.1 o.q tid := names.mono a.grow
        rcases List.mem_cons.1 m with rfl | m
        · exact .inr ⟨_, names', seat.symm⟩
        rcases List.mem_cons.1 m with rfl | m
        · exact .inr ⟨_, names', sent k ((full k).1 (by rw [z]; rfl)) s (a.fewer _ _ _ _ id z')⟩
        · exact .inl m
    obtain ⟨⟨a, rid, d⟩, b⟩ := (runs.leaves kept).support G (hb i) y m
    exact ⟨good.after ok b a nofun (few.trans (requests_le ..)) fun _ _ _ h => (by rw [d] at h; cases h), requests_le ..⟩

/-! ## A machine stores keys once -/
def stores : Ask E L CT → Bool | .key (.keep ..) => true | _ => false
def Listing (s : Seat L) (x : KeyCall L kem.CT) (t t' : Lasting L kem) : Prop :=
  t'.2.kept = if stores (E := E) (.key x) then s :: t.2.kept else t.2.kept
theorem vault_listing (F : Prims E L kem.CT) (C level strict) (m : Means L kem V) (s x k v) :
    Leaves (fun y => Listing (E := E) s x (k, v) (k, y.2)) (vault F C level strict m (s, x) v) := by
  cases x <;> simp only [vault]
  case link r me k tid got => cases ((v.ring s).sent r k).filter fun _ => s ∉ C; exacts [rfl, leaves_map _ fun _ => rfl]
  case test => split_ifs; exacts [rfl, leaves_map _ fun _ => rfl]
  all_goals exact leaves_map _ fun _ => rfl
theorem listing_quiet {p : Steps E L kem.CT α} {i} (q : Law.Calls stores p 0) {K} (s : u.2.2.kept = K) :
    Runs F (Listing (E := E) i) p u fun _ u' => u'.2.2.kept = K :=
  runs_quiet (I := fun u : Trace E L × Lasting L kem => u.2.2.kept = K) q (fun _ _ _ s => s)
    (fun _ _ _ _ e s n => Eq.trans n ((if_neg (by simp [e])).trans s)) s
/-- A step lists its machine only when it stores a share, and a stored share stays. -/
theorem step_listing (c : Core E L) (i r) (x : Command (types L kem.EK) ⊕ Input ⊕ Msg kem.CT) :
    Runs F (Listing (E := E) i) (c.step r x) u fun y u' => u'.2.2.kept = u.2.2.kept ∧ (c.held.isSome → y.2.held.isSome) ∨
      c.held.isNone ∧ y.2.held.isSome ∧ u'.2.2.kept = i :: u.2.2.kept := by
  have calm {β : Type} {p : Steps E L kem.CT (β × Core E L)} (q : Law.Calls stores p 0) (l : Leaves (·.2.held = c.held) p) :
      Runs F (Listing (E := E) i) p u fun y u' => u'.2.2.kept = u.2.2.kept ∧ (c.held.isSome → y.2.held.isSome) ∨
        c.held.isNone ∧ y.2.held.isSome ∧ u'.2.2.kept = i :: u.2.2.kept :=
    ((listing_quiet q rfl).leaves l).mono fun _ _ h => .inl ⟨h.1, h.2 ▸ id⟩
  have links (me tid) (caps : Number → Option kem.CT) : Law.Calls stores (each 256 fun k => (caps k).elim (pure ()) fun got =>
      keys (.link r me k tid got) : Steps E L kem.CT _) 0 :=
    calls_each (n := 0) fun j => by cases caps j; exacts [calls_pure _, free_call rfl]
  unfold Core.step
  dsimp only
  split
  · exact .inl ⟨rfl, id⟩
  · cases c.held; exact .inl ⟨rfl, nofun⟩
    exact (listing_quiet (calls_via (k := 0) (calls_none _) fun y => by cases y <;> exact calls_call _ le_rfl) rfl).map
      fun _ _ h => .inl ⟨h, fun _ => rfl⟩
  · split_ifs; swap; exact .inl ⟨rfl, id⟩
    cases c.role _; exact .inl ⟨rfl, id⟩
    refine (calm ?_ ?_).map fun _ _ => id <;> unfold greet
    · exact calls_add (n := 0) (m := 0) (calls_sample _) fun _ => calls_add (n := 0) (m := 0) (free_call rfl) fun _ =>
        calls_add (n := 0) (m := 0) (free_call rfl) fun _ => calls_add (n := 0) (m := 0) (free_whenever fun _ => free_call rfl)
          fun _ => calls_pure _
    · iterate 4 refine leaves_bind (leaves_true _) fun _ _ => ?_
      rfl
  refine Runs.map (P := fun y u' => u'.2.2.kept = u.2.2.kept ∧ (c.held.isSome → y.2.held.isSome) ∨
    c.held.isNone ∧ y.2.held.isSome ∧ u'.2.2.kept = i :: u.2.2.kept) ?_ fun _ _ => id
  unfold advance
  dsimp only
  split
  case h_6 =>
    split_ifs with ok; swap; exact .inl ⟨rfl, id⟩
    refine fun _ t (n : t.2.kept = i :: u.2.2.kept) => Runs.map (listing_quiet (u := (_, t)) ?_ n) fun _ _ h => .inr ⟨ok.2.2.2, rfl, h⟩
    exact free_whenever fun _ => free_call rfl
  all_goals
    refine calm ?_ ?_
    · repeat' first
        | exact calls_pure _ | exact free_call rfl | exact free_whenever fun _ => free_call rfl
        | exact Law.calls_map.2 (free_whenever fun _ => free_call rfl)
        | with_reducible exact links ..
        | refine calls_ite ?_ ?_ | refine calls_add (n := 0) (m := 0) ?_ fun _ => ?_
    · repeat' first
        | exact leaves_pure rfl | exact leaves_map _ fun _ => rfl | split_ifs | refine leaves_bind (leaves_true _) fun _ _ => ?_
variable (F) in
def Once (w : Players F × Lasting L kem) : Prop := w.2.2.kept.Nodup ∧ ∀ s ∈ w.2.2.kept, (w.1.core s).held.isSome
theorem once_step (G : (z : Z) → V z) {ora} {box : Box L kem.CT V (Lasting L kem)}
    (hb : ∀ s x t, ∀ y ∈ (fixed G (box (s, x) t)).support, Listing (E := E) s x t y.2) (w : Players F × Lasting L kem) (i r x)
    (good : Once F w) : ∀ y ∈ (fixed G (stepping F ora box w i r x)).support, Once F (next F w i r x y) := fun y m => by
  have stay (s) (h : (w.1.core s).held.isSome) (own : (w.1.core i).held.isSome → y.1.2.held.isSome) :
      (update w.1.core i y.1.2 s).held.isSome := by
    by_cases e : s = i
    · subst e; rw [update_self]; exact own h
    · rwa [update_of_ne e]
  rcases (step_listing (w.1.core i) i r x).support G (hb i) y m with ⟨a, b⟩ | ⟨a, b, c⟩
  · exact ⟨a ▸ good.1, fun s h => stay s (good.2 s (a ▸ h)) b⟩
  · refine ⟨c ▸ List.nodup_cons.2 ⟨fun h => by simpa [Option.isNone_iff_eq_none.1 a] using good.2 i h, good.1⟩, fun s h => ?_⟩
    rcases List.mem_cons.1 (c ▸ h) with rfl | h
    · show (update w.1.core s y.1.2 s).held.isSome; rwa [update_self]
    · exact stay s (good.2 s h) fun _ => b
theorem Rare.and {p : PMF α} {Good Q : α → Prop} {n k K μ} (h : Rare p Good n k K μ) (q : ∀ a ∈ p.support, Q a) :
    Rare p (fun a => Good a ∧ Q a) n k K μ :=
  h.imp (fun h a m => ⟨⟨(h a m).1, q a m⟩, (h a m).2⟩) fun h => ⟨h.1, le_trans (avg_le_avg fun a m => by simp [fails, q a m]) h.2⟩
end Graupel.Reshare.Out
