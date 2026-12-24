import Common.Hops.Proof.On
import MoulinHelped.Proof.LinkHideEarly
open Common Common.Hop MoulinMajority.Linking.Hide
noncomputable section
namespace MoulinHelped.Linking.Hide
open Classical Function Shared.Games Moulin.Proof Common Shared.Gauss
variable {G : Setup} {α α' β : Type} {M : ℕ} [NeZero M] {s : HiddenStore G} {w : ℕ} {T : Tab LA} {T' : Tab (BA M)}

abbrev early (M : ℕ) := under (V := KA M) LA (Key.earlyCall (N := Common.Dig) (Y := fun _ : Rest => Stream) (may M))
omit [NeZero M] in
theorem five_alike (j : Early s w T T') {z} (h : Alike z) : Coup νL (νB M) ((·, ()) <$> call z) T (early M (.inr z) ()) T'
    fun y U y' U' => y.1 = y'.1 ∧ Early s w U U' :=
  .cell (z := z) (z' := Sum.inl z) id (PMF.map_id _) ((j.alike z h).trans (Option.map_id_apply ..).symm) (fun _ _ => .ret ⟨rfl, j⟩) fun _ _ => .ret ⟨rfl, j.put_alike h _⟩
omit [NeZero M] in
theorem five_base (j : Early s w T T') (n : Common.Dig) (x : Rest) {f : Stream → α} {f' : Stream → α'} {P : α → α' → Prop}
    (h : ∀ u, P (f u) (f' u)) : Coup νL (νB M) (.ask (ledAt n x) fun u => .ret (f u)) T (.ask (.inr (.base n x)) fun u => .ret (f' u)) T'
      fun y U y' U' => P y y' ∧ Early s w U U' :=
  .cell (z := ledAt n x) (z' := Sum.inr (Keyed.Cell.base n x)) id (PMF.map_id _) ((j.base n x).trans (Option.map_id_apply ..).symm) (fun _ _ => .ret ⟨h _, j⟩) fun _ _ => .ret ⟨h _, j.put_base n x _⟩
theorem five_name (j : Early s w T T') (val : Valid s) (len : s.names.length ≤ M) {c : ℕ} (l : c < s.names.length)
    {f : Bytes → Lv α} {f' : Common.Dig → Prog _ (BA M) α'} {P}
    (h : ∀ n U U', Early s w U U' → Coup νL (νB M) (f (List.ofFn n)) U (f' n) U' P) :
    Coup νL (νB M) (nameOf 5 s c >>= f) T (.ask (.inr (.name (.ofNat M c, false))) f') T' P := by
  obtain ⟨i, rfl⟩ : ∃ i : Fin M, i.val = c := ⟨⟨c, l.trans_le len⟩, rfl⟩
  have e : Fin.ofNat M i.val = i := Fin.ext (Nat.mod_eq_of_lt i.2)
  have u := j.name i
  rw [e, nameOf]; unfold nameVal at u
  cases o : s.made.find? (·.2 = i.val) with
  | none =>
    rw [o] at u
    refine .cell (z := Sum.inr (Names.name i)) (z' := Sum.inr (Keyed.Cell.name (i, false))) (id : Common.Dig → Common.Dig) (PMF.map_id _)
      (u.trans (Option.map_id_apply ..).symm) (fun v _ => ?_) fun _ v => ?_
    exacts [h v _ _ j, h v _ _ (j.put_seed i l o _)]
  | some x =>
    rw [o] at u
    refine .cell (z := runAt x.1) head head_law u (fun v _ => ?_) fun _ v => ?_
    · show Coup _ _ (f (v.read 0 64)) _ _ _ _; rw [read_head]; exact h _ _ _ j
    · show Coup _ _ (f (v.read 0 64)) _ _ _ _; rw [read_head]; exact h _ _ _ (j.put_run val i o v)
theorem five_svc (val : Valid s) (len : s.names.length ≤ M) (x : Svc) (ok : Under s.names.length x) (j : Early s w T T') :
    Coup νL (νB M) ((·, ()) <$> five s x) T ((boxed x).serve (early M) ()) T' fun y U y' U' => y.1 = y'.1 ∧ Early s w U U' := by
  cases x with
  | g a y =>
    by_cases h : Led y
    · obtain ⟨n, t, rfl⟩ := h
      rw [boxed_led]; exact five_base j n (a, t) (P := fun y y' : Stream × Unit => y.1 = y'.1) fun _ => rfl
    · rw [boxed, dif_neg h]; exact five_alike j (.inr ⟨a, y, rfl, h⟩)
  | «at» c a y ok' =>
    simp only [five, _root_.map_bind]
    exact five_name j val len ok fun n U U' j' => five_base j' n (a, y) (P := fun y y' : Stream × Unit => y.1 = y'.1) fun _ => rfl
  | «show» c => exact five_name j val len ok fun n U U' j' => .ret ⟨rfl, j'⟩
omit [NeZero M] in
theorem five_each (h : Hd M) (key : Common.Dig) {n : ℕ} (x : Fin n → Rest) (ok : ∀ i, may M h (x i)) : ∀ T T', Early s w T T' →
    T' (.inr (.name h)) = some key → Coup νL (νB M) (each n fun i => pub (.g (x i).1 (encode [List.ofFn key] ++ (x i).2))) T
      ((each n fun i => (.ask (.inl (.eval h (x i) (ok i))) .ret : Kp M Stream)).serve (early M) ()) T'
      fun y U y' U' => y = y'.1 ∧ Early s w U U' := by
  induction n with
  | zero => exact fun _ _ j _ => .ret ⟨rfl, j⟩
  | succ n ih =>
    intro T T' j e
    simp only [each, serve_seq]
    refine Coup.bind (P := fun y U y' U' => y = y'.1 ∧ Early s w U U' ∧ U' (.inr (.name h)) = some key) (.heldRight e ?_) ?_
    · exact .cell (z := ledAt key (x 0)) (z' := Sum.inr (Keyed.Cell.base key (x 0))) id (PMF.map_id _) ((j.base _ _).trans (Option.map_id_apply ..).symm) (fun _ _ => .ret ⟨rfl, j, e⟩)
        fun _ _ => .ret ⟨rfl, j.put_base _ _ _, (update_of_ne (by simp) ..).trans e⟩
    · rintro a U ⟨a', _⟩ U' ⟨rfl, j', e'⟩
      refine (ih (fun i => x i.succ) (fun i => ok i.succ) U U' j' e').bind ?_
      rintro v U ⟨v', _⟩ U' ⟨rfl, j''⟩
      exact .ret ⟨rfl, j''⟩
theorem five_wide (j : Early s w T T') (l : w < M) :
    Coup νL (νB M) (fresh 64 >>= fun key => each 4 fun i => pub (.g (label "draw") (encode [key, text "wide", le 2 i]))) T
      ((wides (.ofNat M w, true)).serve (early M) ()) T' fun y U y' U' => y = y'.1 ∧ Early s (w + 1) U U' := by
  have e : (Fin.ofNat M w).val = w := Nat.mod_eq_of_lt l
  have n := j.wide (.ofNat M w) e.ge
  obtain ⟨K, hK⟩ : ∃ K, (wides (.ofNat M w, true)).serve (early M) () = .ask (.inr (.name (.ofNat M w, true))) K := ⟨_, rfl⟩
  refine .right (q' := .ask (.inr (.name (.ofNat M w, true))) fun _ => (wides (.ofNat M w, true)).serve (early M) ()) ?_ ?_
  · rw [hK, lazyT_ask_none _ n, lazyT_ask_none _ n]
    exact congrArg _ (funext fun v => (lazyT_ask_some K (update_self ..)).symm)
  · refine .drawCell (z' := Sum.inr (Keyed.Cell.name (Fin.ofNat M w, true))) n fun (v : Common.Dig) => ?_
    have u : (fun i : Fin 4 => pub (.g (label "draw") (encode [List.ofFn v, text "wide", le 2 i]))) =
        fun i => pub (.g (wideAt i).1 (encode [List.ofFn v] ++ (wideAt i).2)) := funext fun i => by rw [encode_cons]; rfl
    show Coup _ _ (each 4 fun i : Fin 4 => pub (.g (label "draw") (encode [List.ofFn v, text "wide", le 2 i]))) _ _ _ _
    rw [u]
    exact five_each _ v wideAt (fun _ => draw_ok) _ _ (j.put_wide _ e _) (update_self ..)
variable (k : Kit G)
def Five (M m : ℕ) (σ : HiddenStore G × Log) (T : Tab LA) (τ : ((HiddenStore G × Log) × ℕ) × Unit) (T' : Tab (BA M)) : Prop :=
  τ.1.1 = σ ∧ σ.1.disclosed = [] ∧ Valid σ.1 ∧ σ.1.names.length + m ≤ M ∧ τ.1.2 + m ≤ M ∧ Early σ.1 τ.1.2 T T'
theorem five_step (x : SecretCall G) (m σ T τ T') (h : Five M (m + (!Sec.isOra x).toNat) σ T τ T') :
    Coup νL (νB M) (noted k (level k 5) x σ) T (Law.nest (host k) (early M) x τ) T' fun y U y' U' => y.1 = y'.1 ∧ Five M m y.2 U y'.2 U' := by
  obtain ⟨⟨⟨s, g⟩, w⟩, _⟩ := τ
  obtain ⟨rfl, sh, val, l1, l2, j⟩ := h
  dsimp only at sh val l1 l2 j
  by_cases hw : x = .wideMask
  · subst hw
    rw [noted, level, if_pos (by decide), Law.nest, host, serve_map, ← _root_.map_bind, Functor.map_map, Functor.map_map]
    refine .map ((five_wide j (by simp [Sec.isOra] at l2; omega)).mono ?_)
    rintro v U ⟨v', _⟩ U' ⟨rfl, j'⟩
    exact ⟨rfl, rfl, sh, val, by dsimp only; omega, by simp [Sec.isOra] at l2; dsimp only; omega, j'⟩
  rw [Law.nest, host_rest k hw, rest, serve_map, Functor.map_map]
  cases o : op s x with
  | some p =>
    rw [noted, level_five k s o sh, Option.elim_some, serve_map, serve_via, via_eq, Functor.map_map, Functor.map_map, Functor.map_map]
    refine .map ((coup_serve (fun _ U _ U' => Early s w U U') (fun y _ U _ U' ok j => five_svc val (by omega) y ok j)
      (under_op s o val) () T () T' j).mono ?_)
    rintro ⟨v, _⟩ U ⟨v', _⟩ U' ⟨rfl, j'⟩
    exact ⟨rfl, by rw [note_op k o], sh, val, by dsimp only; omega, by dsimp only; omega, j'⟩
  | none =>
    have msg : Sec.isOra x = true → Leaves (fun r => r.2 = s) (level k 5 s x) := fun a => by
      cases x <;> first | exact leaves_map _ fun _ => rfl | cases a
      next f => cases f <;> first | exact fun _ => rfl | cases o
    rw [Option.elim_none, noted, side, Hop.via_map, serve_map, serve_via, Functor.map_map]
    have c := coup_serve (a := fun z u => (·, u) <$> call z) (b := fun z t => (Prog.ask (.inr z) .ret : Kp M _).serve (early M) t)
      (fun _ U _ U' => Early s w U U') (fun z _ U _ U' ok j => five_alike j (.inl ok)) (free_level k s o hw) () T () T' j
    have c' : Coup νL (νB M) (level k 5 s x) T ((level k 5 s x).serve (fun z t => (Prog.ask (.inr z) .ret : Kp M _).serve (early M) t) ())
        T' fun y U y' U' => y = y'.1 ∧ Early s w U U' := by
      nth_rewrite 1 [← via_self (level k 5 s x)]
      rw [via_eq, ← id_map ((level k 5 s x).serve (fun z t => (Prog.ask (.inr z) .ret : Kp M _).serve (early M) t) ())]
      exact .map c
    refine .map ?_
    by_cases a : Sec.isOra x
    · refine (c'.leaves (msg a)).mono ?_
      rintro ⟨v, s'⟩ U ⟨_, _⟩ U' ⟨rfl, rfl, j'⟩
      exact ⟨rfl, rfl, sh, val, by dsimp only at *; omega, by dsimp only; omega, j'⟩
    · refine (c'.leaves (next_level k s o hw)).mono ?_
      rintro ⟨v, s'⟩ U ⟨_, _⟩ U' ⟨n, rfl, j'⟩
      have := (val.next n).2
      simp only [a, Bool.not_false, Bool.toNat_true] at l1 l2
      exact ⟨rfl, rfl, n.1.trans sh, (val.next n).1, by dsimp only at *; omega, by dsimp only; omega, j'.next val n⟩
theorem five_le (C : Caller G) {N : ℕ} (hN : Sends Sec.isOra C N) (l : N ≤ M) :
    (lvl k 5).chance C ≤ (Keyed.early (may M) fun _ : Rest => unif Stream).chance ((layer M k).run C) := by
  have e : Keyed.early (N := Common.Dig) (may M) (fun _ : Rest => unif Stream) =
      Hop.box (Keyed.Cell.law fun _ => unif Stream) () (Key.earlyCall (may M)) fun _ => True := by unfold Keyed.early; congr 1
  rw [e, Hop.box, comp_on]
  refine on_le_count Sec.isOra N (Five M) (.draw fun x => .ret ⟨rfl, rfl, rfl, ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩, by simpa, by simpa, ?_⟩)
    (five_step k) (fun b m σ U τ U' h => ?_) hN
  · exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  · rw [← h.1]; exact le_of_eq (congrArg (fun c => (PMF.pure c : PMF Bool) true) (by simp))
end MoulinHelped.Linking.Hide
