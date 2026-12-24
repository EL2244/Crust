import Common.HintMlwe.Proof.Sample
import Common.Hops.Proof.On
import MoulinHelped.Proof.LinkHideLate
open Common Common.Hop MoulinMajority.Linking.Hide
noncomputable section
namespace MoulinHelped.Linking.Hide
open Classical Function Shared.Games Moulin.Proof Common Shared.Gauss
variable {G : Setup} {α : Type} {M : ℕ} {w : ℕ} {T : Tab (BA M)} {T' : Tab LA} {l : List (Hd M × Common.Dig)} {sh : List (ℕ × Bytes)}

abbrev late (M : ℕ) := under (V := KA M) LA (Key.lateCall (N := Common.Dig) (Y := fun _ : Rest => Stream) (may M))
abbrev Both (w : ℕ) (l : List (Hd M × Common.Dig)) (T : Tab (BA M)) (sh : List (ℕ × Bytes)) (T' : Tab LA) : Prop := Lists l sh ∧ Late w T T'
theorem six_alike {β : Type} (j : Late w T T') {z} (h : Alike z) (b : β) : Coup (νB M) νL (late M (.inr z) l) T ((·, b) <$> call z) T'
    fun y U y' U' => y.1 = y'.1 ∧ y.2 = l ∧ y'.2 = b ∧ Late w U U' :=
  .cell (z := Sum.inl z) (z' := z) id (PMF.map_id _) ((j.alike z h).trans (Option.map_id_apply ..).symm)
    (fun _ _ => .ret ⟨rfl, rfl, rfl, j⟩) fun _ _ => .ret ⟨rfl, rfl, rfl, j.put_alike h _⟩
theorem six_base (j : Both w l T sh T') (n : Common.Dig) (x : Rest) :
    Coup (νB M) νL (.ask (.inr (.base n x)) fun u => .ret (u, l)) T (.ask (ledAt n x) fun u => .ret (u, sh)) T'
      fun (y : Stream × _) U (y' : Stream × _) U' => y.1 = y'.1 ∧ Both w y.2 U y'.2 U' :=
  .cell (z := Sum.inr (Keyed.Cell.base n x)) (z' := ledAt n x) id (PMF.map_id _) ((j.2.base n x).trans (Option.map_id_apply ..).symm)
    (fun _ _ => .ret ⟨rfl, j⟩) fun _ _ => .ret ⟨rfl, j.1, j.2.put_base n x _⟩
theorem six_own (j : Both w l T sh T') (h : Fin M) (x : Rest) :
    Coup (νB M) νL (.ask (.inr (.own (h, false) x)) fun u => .ret (u, l)) T (.ask (ownAt h x) fun u => .ret (u, sh)) T'
      fun (y : Stream × _) U (y' : Stream × _) U' => y.1 = y'.1 ∧ Both w y.2 U y'.2 U' :=
  .cell (z := Sum.inr (Keyed.Cell.own (h, false) x)) (z' := ownAt h x) id (PMF.map_id _)
    ((j.2.own h x).trans (Option.map_id_apply ..).symm) (fun _ _ => .ret ⟨rfl, j⟩) fun _ _ => .ret ⟨rfl, j.1, j.2.put_own h x _⟩
variable [NeZero M]
theorem six_svc (x : Svc) (ok : Under M x) (j : Both w l T sh T') :
    Coup (νB M) νL ((boxed x).serve (late M) l) T (six x sh) T' fun y U y' U' => y.1 = y'.1 ∧ Both w y.2 U y'.2 U' := by
  have fin {c : ℕ} (u : c < M) : ∃ i : Fin M, i.val = c ∧ Fin.ofNat M c = i := ⟨⟨c, u⟩, rfl, Fin.ext (Nat.mod_eq_of_lt u)⟩
  cases x with
  | g a y =>
    by_cases h : Led y
    · obtain ⟨n, t, rfl⟩ := h
      rw [boxed_led, six]
      show Coup _ _ (second (Key.rd n (a, t) l (Key.shownAt (may M) l n (a, t))) >>= fun r => .ret (r.1, r.2)) _ _ _ _
      by_cases ok : a = label "audit"
      · have e : Key.shownAt (may M) l n (a, t) = none := by simp [Key.shownAt, ok]
        have e' : (sh.find? fun p => a ≠ label "audit" ∧ encode [p.2] <+: encode [List.ofFn n] ++ t) = none := by simp [ok]
        rw [e, e']; exact six_base j n (a, t)
      · have e : Key.shownAt (may M) l n (a, t) = (l.find? (·.2 = n)).map (·.1) := by simp [Key.shownAt, ok]
        have f := j.1.find n
        rw [e, j.1.led ok]
        cases o : l.find? (·.2 = n) with
        | none => rw [o, Option.map_none, Option.map_eq_none_iff] at f; rw [f]; exact six_base j n (a, t)
        | some p =>
          rw [o, Option.map_some, Option.map_eq_some_iff] at f
          obtain ⟨q, f, c⟩ := f
          have q2 : q.2 = List.ofFn n := by simpa using List.find?_some f
          have p2 : p.1 = (p.1.1, false) := Prod.ext rfl (j.1.named p (List.mem_of_find?_eq_some o))
          rw [f, Option.map_some, p2]
          simp only [q2, c, List.drop_left]
          exact six_own j p.1.1 (a, t)
    · rw [boxed, dif_neg h, six, j.1.unled a h]
      have c := six_alike (l := l) j.2 (z := .inl (.pub (.g a y))) (.inr ⟨a, y, rfl, h⟩) sh
      exact c.mono fun _ _ _ _ u => ⟨u.1, u.2.1 ▸ u.2.2.1 ▸ j.1, u.2.2.2⟩
  | «at» c a y ok' => obtain ⟨i, rfl, e⟩ := fin ok; rw [boxed, e]; exact six_own j i (a, y)
  | «show» c =>
    obtain ⟨i, rfl, e⟩ := fin ok
    have f := j.1.look i
    rw [boxed, e, six]
    show Coup _ _ (second (Key.lateCall (may M) (.show (i, false)) l) >>= fun r => .ret (List.ofFn r.1, r.2)) _ _ _ _
    rw [Key.lateCall]; split
    · next p o =>
      rw [show l.find? (·.1 = (i, false)) = some p by convert o] at f
      rw [f]; exact .ret ⟨rfl, j.1.old f, j.2⟩
    · next o =>
      rw [show l.find? (·.1 = (i, false)) = none by convert o] at f
      rw [f]; exact .draw fun n => .ret ⟨rfl, j.1.new i n, j.2⟩
omit [NeZero M] in
theorem six_each (h : Fin M) (lt : h.val < w) {n : ℕ} (x : Fin n → Rest) (inj : Injective x) (ok : ∀ i, may M (h, true) (x i)) :
    ∀ T, Late w T T' → (∀ i, T (.inr (.own (h, true) (x i))) = none) →
    Coup (νB M) νL ((each n fun i => (.ask (.inl (.eval (h, true) (x i) (ok i))) .ret : Kp M Stream)).serve (late M) l) T
      (each n fun _ => sample (unif Stream)) T' fun y U y' U' => y.1 = y' ∧ y.2 = l ∧ U' = T' ∧ Late w U T' := by
  induction n with
  | zero => exact fun _ j _ => .ret ⟨rfl, rfl, rfl, j⟩
  | succ n ih =>
    intro T j e
    simp only [each, serve_seq]
    refine .cellDraw (z := Sum.inr (Keyed.Cell.own (h, true) (x 0))) (e 0) fun (v : Stream) => ?_
    refine (ih (fun i => x i.succ) (fun a b u => Fin.succ_injective _ (inj u)) (fun i => ok i.succ) _ (j.put_wide h lt _ _) fun i => ?_).bind ?_
    · exact (update_of_ne (fun u => Fin.succ_ne_zero i (inj (by simpa using u))) ..).trans (e i.succ)
    · rintro ⟨v, _⟩ U v' U' ⟨rfl, rfl, rfl, j'⟩
      exact .ret ⟨rfl, rfl, rfl, j'⟩
theorem six_wide (j : Late w T T') (lt : w < M) : Coup (νB M) νL ((wides (.ofNat M w, true)).serve (late M) l) T
    (sample ((unif (Fin 4 → Stream)).map wideOf)) T' fun y U y' U' => wideOf y.1 = y' ∧ y.2 = l ∧ Late (w + 1) U U' := by
  have e : (Fin.ofNat M w).val = w := Nat.mod_eq_of_lt lt
  refine .right (q' := wideOf <$> each 4 fun _ => sample (unif Stream)) ?_ ?_
  · rw [lazyT_map, lazyT_each, HintMlwe.each_unif, PMF.map_comp]
    show ((unif (Fin 4 → Stream)).map wideOf).bind (fun b => PMF.pure (b, T')) = _
    rw [PMF.bind_map]; congr 1
  · rw [← id_map ((wides _).serve _ _)]
    refine .map ((six_each (w := w + 1) _ (by omega) wideAt wideAt_inj (fun _ => draw_ok) T
      ⟨j.alike, j.base, j.own, fun h u => j.wide h (by omega)⟩ fun i => j.wide _ e.ge _).mono ?_)
    rintro ⟨v, _⟩ U v' U' ⟨rfl, rfl, rfl, j'⟩
    exact ⟨rfl, rfl, j'⟩
variable (k : Kit G)
def Six (M m : ℕ) (τ : ((HiddenStore G × Log) × ℕ) × List (Hd M × Common.Dig)) (T : Tab (BA M)) (σ : HiddenStore G × Log) (T' : Tab LA) : Prop :=
  ∃ sh, σ = ({ τ.1.1.1 with disclosed := sh }, τ.1.1.2) ∧ τ.1.1.1.fixed = [] ∧ Valid τ.1.1.1 ∧ τ.1.1.1.names.length + m ≤ M ∧
    τ.1.2 + m ≤ M ∧ Both τ.1.2 τ.2 T sh T'
theorem Only.mono {Q : Type} {R : Q → Type} {ok ok' : Q → Prop} {p : Prog Q R α} (h : Only ok p) (u : ∀ x, ok x → ok' x) : Only ok' p := by
  induction p with
  | ret a => trivial
  | draw q f ih => exact fun b => ih b (h b)
  | ask x f ih => exact ⟨u x h.1, fun r => ih r (h.2 r)⟩
theorem six_step (x : SecretCall G) (m τ T σ T') (h : Six M (m + (!Sec.isOra x).toNat) τ T σ T') :
    Coup (νB M) νL (Law.nest (host k) (late M) x τ) T (noted k (level k 6) x σ) T' fun y U y' U' => y.1 = y'.1 ∧ Six M m y.2 U y'.2 U' := by
  obtain ⟨⟨⟨s, g⟩, w⟩, l⟩ := τ
  obtain ⟨sh, rfl, fx, val, l1, l2, j⟩ := h
  dsimp only at fx val l1 l2 j
  by_cases hw : x = .wideMask
  · subst hw
    rw [noted, level, if_neg (by decide), Law.nest, host, serve_map, Functor.map_map]
    refine .map ?_
    show Coup _ _ _ _ ((·, { s with disclosed := sh }) <$> sample _) _ _
    rw [← id_map ((wides _).serve _ _)]
    refine .map ((six_wide j.2 (by simp [Sec.isOra] at l2; omega)).mono ?_)
    rintro ⟨v, _⟩ U v' U' ⟨rfl, rfl, j'⟩
    exact ⟨rfl, sh, rfl, fx, val, by dsimp only; omega, by simp [Sec.isOra] at l2; dsimp only [id]; omega, j.1, j'⟩
  rw [Law.nest, host_rest k hw, rest, serve_map, Functor.map_map]
  cases o : op s x with
  | some p =>
    have o' : op { s with disclosed := sh } x = some p := by cases x <;> exact o
    rw [Option.elim_some, noted, level_six k _ o' fx, serve_map, serve_via, Functor.map_map, Functor.map_map]
    refine .map ((coup_serve (Both w) (fun y _ U _ U' ok j => six_svc y ok j)
      ((under_op s o val).mono fun y u => by cases y <;> first | trivial | exact lt_of_lt_of_le u (by omega)) l T sh T' j).mono ?_)
    rintro ⟨v, l'⟩ U ⟨v', sh'⟩ U' ⟨rfl, j'⟩
    exact ⟨rfl, sh', by rw [note_op k o'], fx, val, by dsimp only; omega, by dsimp only; omega, j'⟩
  | none =>
    have msg : Sec.isOra x = true → Leaves (fun r => r.2 = s) (level k 5 s x) := fun a => by
      cases x <;> first | exact leaves_map _ fun _ => rfl | cases a
      next f => cases f <;> first | exact fun _ => rfl | cases o
    rw [Option.elim_none, noted, noted, level_rest k s o hw, side, Hop.via_map, serve_map, serve_via, Functor.map_map, Functor.map_map]
    have c := coup_serve (b := fun z u => (·, u) <$> call z) (a := fun z t => (Prog.ask (.inr z) .ret : Kp M _).serve (late M) t)
      (fun t U _ U' => t = l ∧ Late w U U') (fun z _ U _ U' ok j => (six_alike j.2 (.inl ok) ()).mono
        fun _ _ _ _ u => ⟨u.1, u.2.1.trans j.1, u.2.2.2⟩) (free_level k s o hw) l T () T' ⟨rfl, j.2⟩
    have c' : Coup (νB M) νL ((level k 5 s x).serve (fun z t => (Prog.ask (.inr z) .ret : Kp M _).serve (late M) t) l) T
        (level k 5 s x) T' fun y U y' U' => y.1 = y' ∧ y.2 = l ∧ Late w U U' := by
      nth_rewrite 2 [← via_self (level k 5 s x)]
      rw [via_eq, ← id_map ((level k 5 s x).serve (fun z t => (Prog.ask (.inr z) .ret : Kp M _).serve (late M) t) l)]
      exact .map c
    refine .map ?_
    by_cases a : Sec.isOra x
    · refine (c'.leaves' (msg a)).mono ?_
      rintro ⟨⟨v, s'⟩, _⟩ U _ U' ⟨n, rfl, rfl, j'⟩
      cases n
      exact ⟨rfl, sh, by rw [note_shown], fx, val, by dsimp only at *; omega, by dsimp only; omega, j.1, j'⟩
    · refine (c'.leaves' (next_level k s o hw)).mono ?_
      rintro ⟨⟨v, s'⟩, _⟩ U _ U' ⟨n, rfl, rfl, j'⟩
      have := (val.next n).2
      simp only [a, Bool.not_false, Bool.toNat_true] at l1 l2
      exact ⟨rfl, sh, by rw [note_shown], n.2.1.trans fx, (val.next n).1, by dsimp only at *; omega, by dsimp only; omega, j.1, j'⟩
theorem le_six (C : Caller G) {N : ℕ} (hN : Sends Sec.isOra C N) (l : N ≤ M) :
    (Keyed.late (may M) fun _ : Rest => unif Stream).chance ((layer M k).run C) ≤ (lvl k 6).chance C := by
  have e : Keyed.late (N := Common.Dig) (may M) (fun _ : Rest => unif Stream) =
      Hop.box (Keyed.Cell.law fun _ => unif Stream) [] (Key.lateCall (may M)) fun _ => True := by
    unfold Keyed.late; congr 1; funext c s
    rcases c with ⟨n, x⟩ | _ | h
    · simp only [Key.lateCall, Key.shownAt]; split <;> simp only [*] <;> rfl
    · rfl
    · rfl
  rw [e, Hop.box, comp_on]
  refine on_le_count Sec.isOra N (Six M) (.draw fun x => .ret ⟨rfl, [], rfl, rfl, ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩,
    by simpa, by simpa, ⟨fun _ h => (by cases h), fun _ => rfl, fun _ => rfl, fun _ h => (by cases h)⟩, ?_⟩)
    (six_step k) (fun b m τ U σ U' h => ?_) hN
  · exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
  · obtain ⟨sh, rfl, -⟩ := h
    exact le_of_eq (congrArg (fun c => (PMF.pure c : PMF Bool) true) (by simp [Log.verdict]))
end MoulinHelped.Linking.Hide
