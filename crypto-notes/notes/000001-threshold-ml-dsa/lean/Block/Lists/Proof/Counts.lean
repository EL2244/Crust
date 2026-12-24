import Block.Lists.Proof.Low
/-! # Calls of the reduction and of the layer over Redraw -/
noncomputable section
namespace BlockLists
open Common Moulin Classical Function BlockSigner
open IdealSigner (Oracle Output Fresh)
open Common.Hop (spends_of leaves_true leaves_bind leaves_map calls_add calls_via calls_one)
variable (F : Form) (D : KeySet) (R : Rule) (C : Caps)

theorem calls_serve {Q Q' σ β : Type} {V : Q → Type} {V' : Q' → Type} {c : Q → Bool} {c' : Q' → Bool} {h : (x : Q) → σ → Prog Q' V' (V x × σ)} {k n : ℕ}
    (u : ∀ x s, Law.Calls c' (h x s) (k * (c x).toNat)) {p : Prog Q V β} (v : Law.Calls c p n) (s : σ) : Law.Calls c' (p.serve h s) (k * n) := by
  induction p generalizing n s with
  | ret a => trivial
  | draw p f ih => exact fun b hb => ih b (v b hb) s
  | ask x f ih => exact Law.calls_mono (calls_add (u x s) fun r => ih r.1 (v.2 r.1) r.2) (by rw [← Nat.mul_add, Nat.add_sub_cancel' v.1])
theorem length_le (τ : Toss) (sid j) : (τ.closing sid j).length ≤ 128 := (List.length_filterMap_le ..).trans_eq (List.length_finRange ..)
theorem calls_coins {c} {b n : ℕ} (h : ∀ no, (c (.inl (.coin no))).toNat ≤ n) (k) (l : List Cell) : ∀ W, Law.Calls c (coins b k l W) (n * l.length) := by
  induction l with
  | nil => exact fun _ => trivial
  | cons x l ih =>
    intro W; rw [coins, List.length_cons]; split_ifs
    · exact ⟨(h _).trans (Nat.le_mul_of_pos_right _ l.length.succ_pos), fun p => Law.calls_mono (ih _) (by
        have := h (nameOf k x); rw [Nat.mul_succ]; omega)⟩
    · exact Law.calls_mono (ih W) (Nat.mul_le_mul_left _ (Nat.le_succ _))
variable (b : ℕ)
theorem showing_serve (τ : Toss) (sid j W) : (showing τ sid j).serve (simulated b) W = .draw (unif Piece) fun x =>
    (fun W' => ((some x, τ.reveal sid j x), W')) <$> coins b (τ.kind sid) ((τ.reveal sid j x).closing sid j) W := by
  simp only [showing, serve_seq, serve_sample, serve_call, simulated, bind_map_left]; rfl
theorem calls_simulated {c : BlockSigner.Call ⊕ Cell → Bool} (x : Call) (u) {n a : ℕ} (s : ∀ y, x = .sign y → (c (.inl y)).toNat ≤ n)
    (g : ∀ y, x = .G y → (c (.inr y)).toNat ≤ n) (o : ¬ x.isOracle → 128 * a ≤ n) (h : ∀ y : BlockSigner.Call, ¬ y.isOracle → (c (.inl y)).toNat ≤ a) :
    Law.Calls c (stacked D C (simulated b) x u) n := by
  have shown (τ : Toss) (sid j) (e : 128 * a ≤ n) : Law.Calls c ((showing τ sid j).serve (simulated b) u.2) n := by
    rw [showing_serve]
    exact fun x _ => Law.calls_map.2 (Law.calls_mono (calls_coins (fun _ => h _ Bool.false_ne_true) ..)
      ((Nat.mul_le_mul_left _ (length_le ..)).trans ((Nat.mul_comm ..).trans_le e)))
  refine Law.calls_map.2 ?_
  rcases x with x | y | _ | _ | _ | _
  · cases x <;> first | trivial | exact ⟨s _ rfl, fun _ => trivial⟩
  · simp only [toss, serve_map, serve_call, simulated, Law.calls_map]
    cases u.2 y; exacts [⟨g _ rfl, fun _ => trivial⟩, trivial]
  · simp only [toss]; split_ifs; exacts [fun _ _ => trivial, trivial]
  · simp only [toss]; split_ifs; exacts [shown _ _ _ (o Bool.false_ne_true), trivial]
  · simp only [toss]; split_ifs; exacts [shown _ _ _ (o Bool.false_ne_true), trivial]
  · simp only [toss]; cases Toss.ready ..
    exacts [trivial, ⟨(h (.block ..) Bool.false_ne_true).trans (le_trans (by omega) (o Bool.false_ne_true)), fun _ => trivial⟩]
theorem calls_run {c : Call → Bool} {c' : BlockSigner.Call → Bool} {k n : ℕ}
    (u : ∀ x s, Law.Calls (onBelow c') (stacked D C (simulated (C.blocks D)) x s) (k * (c x).toNat)) {A : Adversary} (v : Law.Calls c (A ()) n) :
    Law.Calls c' ((reduction D C).run A ()) (k * n) := by
  have a : Law.Calls (onBelow c') ((A ()).serve (stacked D C (simulated (C.blocks D))) (.empty, fun _ => none) >>= fun r => pure r.1) (k * n) :=
    calls_add (m := 0) (calls_serve u v _) fun _ => trivial
  refine Law.calls_map.2 (Law.calls_mono (calls_serve (c := onBelow c') (k := 1) (fun y T => ?_) a _) (by omega))
  rcases y with y | y
  · exact ⟨(one_mul _).ge, fun _ => trivial⟩
  · simp only [keeps]; split; exacts [trivial, fun _ _ => trivial]
theorem sends {A : Adversary} {M} (hM : Sends Call.isOracle A M) : Law.Calls (!BlockSigner.Call.isOracle ·) ((reduction D C).run A ()) (128 * M) :=
  calls_run D C (fun x s => calls_simulated D C _ x s (a := 1) (fun y e => e ▸ Nat.le_mul_of_pos_left _ (by norm_num))
    (fun _ _ => Nat.zero_le _) (fun h => by simp [Bool.eq_false_iff.2 h]) fun _ _ => Bool.toNat_le _) (hM ())
theorem counts : Counts := fun D C A n M hn hM =>
  ⟨fun _ => one_mul n ▸ calls_run D C (fun x s => calls_simulated D C _ x s (a := 0) (fun y e => e ▸ (one_mul _).ge) (fun _ _ => Nat.zero_le _)
      (fun _ => Nat.zero_le _) fun y h => by simp [Bool.eq_false_iff.2 h]) (hn ()), fun _ => sends D C hM⟩
def Short (b : ℕ) (W : Written) : Prop := {x | W x ≠ none}.encard ≤ b
theorem coins_short (k) (l : List Cell) : ∀ W, Short b W → Leaves (Short b) (coins b k l W) := by
  induction l with
  | nil => exact fun _ h => h
  | cons x l ih =>
    intro W h; rw [coins]; split_ifs with c
    · exact fun p => ih _ ((Set.encard_le_encard (t := insert x {y | W y ≠ none}) fun y hy => (Classical.em (y = x)).imp_right fun d => by
        rwa [Set.mem_setOf_eq, update_of_ne d] at hy).trans ((Set.encard_insert_le ..).trans (Order.add_one_le_of_lt c.2)))
    · exact ih W h
theorem stays_short (x : Call) (u : Toss × Written) (h : Short b u.2) : Leaves (fun y => Short b y.2.2) (stacked D C (simulated b) x u) := by
  have shown (τ : Toss) (sid j) : Leaves (fun y => Short b y.2) ((showing τ sid j).serve (simulated b) u.2) := by
    rw [showing_serve]
    exact fun x => leaves_bind (coins_short b _ _ _ h) fun _ h => h
  refine leaves_bind (P := fun y : _ × Written => Short b y.2) ?_ fun _ h => h
  rcases x with x | y | _ | _ | _ | _
  · cases x <;> first | exact h | exact fun _ => h
  · simp only [toss, serve_map, serve_call, simulated]
    cases u.2 y; exacts [fun _ => h, h]
  · simp only [toss]; split_ifs; exacts [fun _ => h, h]
  · simp only [toss]; split_ifs; exacts [shown _ _ _, h]
  · simp only [toss]; split_ifs; exacts [shown _ _ _, h]
  · simp only [toss]; cases Toss.ready ..; exacts [h, fun _ => h]
theorem reads : (reduction D C).Reads Call.isOracle BlockSigner.Call.isOracle Prod.snd reading (max · 1) := by
  refine ⟨?host, ?weigh⟩
  case host =>
    rintro ⟨τ, W⟩ ((z | _ | _ | _ | _ | _ | _ | _ | _ | _) | y | _ | _ | _ | _) hx <;> try cases hx
    · rfl
    · simp only [reduction, stacked, toss, serve_map, serve_call, simulated, reading]; cases W y <;> rfl
  case weigh =>
    rintro W ((z | _ | _ | _ | _ | _ | _ | _ | _ | _) | y | _ | _ | _ | _) k hx <;> try cases hx
    · exact ⟨rfl, le_max_left .., fun _ => trivial⟩
    · simp only [reading]; cases W y; exacts [⟨le_max_right .., fun _ => trivial⟩, trivial]
theorem steps (c : BlockSigner.Call ⊕ Cell → Bool) (a : ℕ) (h : ∀ y : BlockSigner.Call, ¬ y.isOracle → (c (.inl y)).toNat ≤ a) :
    (reduction D C).Steps Call.isOracle c (fun u => Short (C.blocks D) u.2) (128 * a) :=
  ⟨fun _ => show Short _ fun _ => none by simp [Short],
    fun x u hx hu => spends_of (calls_simulated D C _ x u (fun y e => (h y fun o => hx (e ▸ o)).trans (by omega)) (fun y e => (hx (e ▸ rfl)).elim)
      (fun _ => le_rfl) h) (stays_short D C _ x u hu), fun _ _ _ => trivial⟩

abbrev asks : Box ⊕ Oracle → Bool := onBelow (· matches .ask _)
theorem calls_side {β : Type} (p : Prog Oracle Oracle.Answer β) : Law.Calls asks (side p) 0 := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b
  | ask z k ih => exact ⟨le_rfl, ih⟩
theorem calls_toss (x τ) : Law.Calls (fun _ => true) (toss D C x τ) 1 := by
  rcases x with x | y | _ | _ | _ | _
  · cases x <;> first | trivial | exact ⟨le_rfl, fun _ => trivial⟩
  · exact ⟨le_rfl, fun _ => trivial⟩
  · simp only [toss]; split_ifs; exacts [fun _ _ => trivial, trivial]
  · simp only [toss]; split_ifs; exacts [fun _ _ => ⟨le_rfl, fun _ => trivial⟩, trivial]
  · simp only [toss]; split_ifs; exacts [fun _ _ => ⟨le_rfl, fun _ => trivial⟩, trivial]
  · simp only [toss]; cases Toss.ready ..; exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]
theorem calls_low (x z) : Law.Calls asks (lowHost D R C x z) 1 := by
  have other (x) : Law.Calls asks (marked D C (lowBack D R C) x z) 1 :=
    Law.calls_map.2 (Law.calls_map.2 (calls_serve (k := 1) (fun y ⟨u, M⟩ => by
      cases y
      exacts [Law.calls_map.2 (Law.calls_mono (calls_side _) zero_le_one), ⟨le_rfl, fun _ => trivial⟩, trivial,
        ⟨le_rfl, fun _ => Law.calls_map.2 (calls_side _)⟩]) (calls_toss D C x _) _))
  cases x
  case hold => simp only [lowHost]; split_ifs; exacts [⟨Nat.zero_le _, fun _ => trivial⟩, trivial]
  case fall => simp only [lowHost]; split_ifs; exacts [⟨Nat.zero_le _, fun _ => trivial⟩, trivial]
  all_goals exact other _
theorem low_gains (new) (A : Adversary) (v : Gains) (M : ℕ) (hv : v.Bounds Call.isOracle A) (hM : Sends Call.isOracle A M) :
    (v.under (max · 1) (1 * (M + 2))).Bounds (· matches .ask _) ((low F D R C new).run A) := by
  refine (Hop.passes _ _ _ _ _ _ _ _ (low F D R C new) Call.isOracle _ (max · 1) ?_).1 ⟨((.empty, (0, .empty, .empty), ∅), False)⟩ A v _
    ((Hop.owns _ _ _ _ _ _ _ _ (low F D R C new) Call.isOracle asks A M hM).1 (fun _ => True) 1 ⟨fun _ _ _ => trivial,
      fun x s _ _ => spends_of (calls_low D R C x s) (leaves_true _), fun o s _ => Law.calls_map.2 (Law.calls_mono (calls_side _) zero_le_one)⟩) hv
  rintro ((z | _ | _ | _ | _ | _ | _ | _ | _ | _) | y | _ | _ | _ | _) ⟨⟨τ, u, N⟩, m⟩ hx <;> try cases hx
  · exact ⟨.ask (.inr z) .ret, (congrArg (fun b => Prog.ask (Sum.inr z) fun r => .ret (r, (τ, u, N), b)) (or_false m) :),
      fun _ => ⟨le_max_right .., fun _ => trivial⟩⟩
  · exact ⟨.ask (.inl (.ask y)) .ret, (congrArg (fun b => Prog.ask (Sum.inl (Hop.Redraw.Call.ask y)) fun r => .ret (r, (τ, u, N), b)) (or_false m) :),
      fun _ => ⟨rfl, le_max_left .., fun _ => trivial⟩⟩
end BlockLists
