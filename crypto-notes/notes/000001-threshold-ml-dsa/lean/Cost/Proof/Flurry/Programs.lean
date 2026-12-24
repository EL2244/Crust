import Cost.Proof.Flurry.Playing
import Cost.Proof.Flurry.Worlds
import Cost.Proof.Nilas.Top
/-! # Flurry on the machine: the forger, the distinguisher and the solver of MSIS -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Flurry.Honest
open Classical Common _root_.Flurry _root_.Flurry.Setup Val Cost.Mldsa Cost.Ladder Finset Function
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth)
open Cost.Nilas.Core (nth setAt setVal run_setAt)
open Cost.Range (toll library wire toll_mono)
open Data (code)
open Circuit Shape
open Cost.Range (rd up_num ev_store ev_get ev_same signCode signFee route plainAns eufAns ask_wire run_route)
open Cost.Nilas (ex_then ex_if code_pair run_asks wired_of lays_called left)
open Cost.Nilas.Core (ev_put)
variable {F : Form} {G : Setting} {Q β : Type} {R : Q → Type} {g : ℕ} {E : Library} {M : Reduction}

/-! ## Queries go on -/
theorem route_at (k : ℕ) (t : Shape) : ∃ j < 2, ∃ u, query k t = node (known (num j)) u ∧ below k t = Nilas.below j u := by
  unfold below query
  split_ifs
  exacts [⟨0, by decide, _, rfl, rfl⟩, ⟨1, by decide, _, rfl, rfl⟩]
theorem run_query (k : ℕ) (v y s : Val) (h : (query k (known v)).Holds y) : ∃ u n, (below k (known v)).Holds u ∧ n ≤ 8 ∧ run E route (pair y s) = pure (u, n) := by
  unfold below; unfold query at h ⊢
  split_ifs at h ⊢ <;> obtain _ | ⟨a, b⟩ := y <;> try exact h.elim
  all_goals obtain rfl : a = _ := h.1
  exacts [⟨_, 3 + 1 + 1, h, by decide, run_else rfl rfl⟩, ⟨pair (num 1) _, 3 + 4 + 1, ⟨rfl, h⟩, le_rfl, run_then (x := num 1) rfl nofun rfl⟩]
theorem passes_plain (e : M.ans = plainAns) (l) (s : Val) : Passes g E M (known (num 0)) l id s := fun k _ =>
  ⟨fun v y h => let ⟨w, n, a, b, c⟩ := run_query (E := E) k v y s h; ⟨w, n + w.size + 1, a, by omega, by rw [e]; exact run_asks c⟩, fun Λ a t x hx => by
    obtain ⟨j, hj, u, e₁, e₂⟩ := route_at k t
    rw [e₁]; rw [id, e₂] at hx
    exact wired_of rfl e (lays_free (Range.lays_route j hj u _) (lays_called hx)) fun d => by omega⟩
theorem passes_beyond (e : M.ans = eufAns) (l) (s : Val) : Passes g E M (known (num 0)) l (node (known (num 0))) s := fun k _ => ⟨fun v y h => by
    obtain ⟨w, n, a, b, c⟩ := run_query (E := E) k v y s h
    refine ⟨pair (num 0) w, 1 + n + 1 + (pair (num 0) w).size + 1, ⟨rfl, a⟩, by omega, ?_⟩
    rw [e]; refine run_asks ?_
    rw [run]; change Prog.bind (run _ route _) _ = _; rw [c]; rfl, fun Λ a t x hx => by
    obtain ⟨j, hj, u, e₁, e₂⟩ := route_at k t
    rw [e₁]; rw [e₂] at hx
    have h := ((lays_num (L := Λ) (a := a) (g := g) (k := 0)).pair (Range.lays_route j hj u (known s))).mono le_rfl (n' := fun _ => 0) (fun _ => le_rfl) fun _ => Need.sub_all _
    rw [show Shape.both (known (num 0)) (Nilas.below j u) = node (known (num 0)) (Nilas.below j u) by unfold Cost.Nilas.below; split_ifs <;> rfl] at h
    exact wired_of rfl e (lays_free h (lays_called hx)) fun d => by omega⟩
theorem pointwise_marked {w} {I' α' : Type} [Data Q] [∀ x, Data (R x)] [Data I'] [Data α'] [Nonempty α'] {k : ℕ} {m}
    (h : Cost.Plain m M.ans k) (hs : M.ans.simple) {o : Q → Bool} (hm : ∀ y : Q, m (code y) → o y) :
    Law.Pointwise Move.isHash (Sum.elim o fun _ => false) k (around (F := F) (w := w) R E M I' α').host := fun x s hx => by
  refine ⟨(fun r => decode r.1) <$> link E M.ans (pair (code x) s), plain_map _ ?_, ?_⟩
  · rw [link_eq]
    refine plain_via (fun u hu => ?_) (Nilas.plain_marked (h.out _ _) (below_run _ _ hs _))
    rcases u with u | u
    · rw [down]; split_ifs with e
      exacts [⟨hm _ (e.choose_spec.symm ▸ hu), Nat.one_pos, fun _ => trivial⟩, trivial]
    · cases hu
  · exact (if_pos hx).trans (bind_bind (link _ M.ans (pair (code x) s)) (fun r => .ret (decode r.1)) fun a => .ret (a, s)).symm
abbrev tagged : Code := .comp .ask (.pair (.num 0) .id)
theorem asking_plain : Asking (F := F) (wire (Plain F.G) g (long g)) call .ask g := fun x => (ask_wire (R' := Plain F.G) x).mono (fun _ _ => id) (by
  have := toll_mono g (Nat.le_add_right (code x).size 3); omega)
variable [Data β] {ζ : ℕ → ℕ}
theorem asking_beyond : Asking (F := F) (wire (Beyond F.G β) g (beside g ζ)) (raised β) tagged g := fun x =>
  ((ask_wire (R' := Beyond F.G β) (.inl x)).after (k := 3) rfl).mono (fun _ _ => id) (by
    have := toll_mono g (show 1 + (code x).size + 1 ≤ (code x).size + 3 by omega)
    change 1 + (code x).size + 1 + toll g (1 + (code x).size + 1) + beside g ζ (pair (num 0) _) + 3 + 1 ≤ _
    rw [show beside g ζ (pair (num 0) (code x)) = long g (code x) from if_neg nofun]; omega)
theorem query_beyond (y : Step F) (hy : y.isHash) (s : Val) : Ex lib 0 (wire (Beyond F.G β) g (beside g ζ)) (pair (code y) s) (queried (raised β) y) (sized (2 ^ 17)) eufAns
    (2 * (toll g ((code y).size + 2 ^ 10) + long g (pair (code y).fst (code y))) + 7 * (code y).size + 2 ^ 16) := by
  obtain (b | b | _) | _ | _ | _ | _ := y <;> try cases hy
  · have e : (code (.inl (.inr (.g b)) : (Bytes ⊕ Own F.G) ⊕ Bytes)).size = 1 + (2 + (code (.core (.g b) : Step F)).size + 1) + 1 := rfl
    have := toll_mono g (show (code (.inl (.inr (.g b)) : (Bytes ⊕ Own F.G) ⊕ Bytes)).size ≤ (code (.core (.g b) : Step F)).size + 2 ^ 10 by omega)
    have e' : beside g ζ (code (.inl (.inr (.g b)) : (Bytes ⊕ Own F.G) ⊕ Bytes)) = long g (code (.inr (.g b) : Bytes ⊕ Own F.G)) := if_neg nofun
    exact ⟨((ask_wire (R' := Beyond F.G β) (.inl (.inr (.g b)))).after (Nilas.run_tagged (run_then (x := num 1) (m := 3) (n := 4) rfl nofun rfl))).out.left some fun _ _ _ u => ⟨u.1, u.2.trans (by
      change _ ≤ 2 * (_ + long g (code (.inr (.g b) : Bytes ⊕ Own F.G))) + _ + _; omega)⟩⟩
  · have e : (code (.inl (.inl b) : (Bytes ⊕ Own F.G) ⊕ Bytes)).size = 1 + (code (.core (.h b) : Step F)).size + 1 := rfl
    have := toll_mono g (show (code (.inl (.inl b) : (Bytes ⊕ Own F.G) ⊕ Bytes)).size ≤ (code (.core (.h b) : Step F)).size + 2 ^ 10 by omega)
    have e' : beside g ζ (code (.inl (.inl b) : (Bytes ⊕ Own F.G) ⊕ Bytes)) = 0 := (if_neg nofun).trans (if_pos (show num 0 ≠ num 1 from nofun))
    exact ⟨((ask_wire (R' := Beyond F.G β) (.inl (.inl b))).after (Nilas.run_tagged (run_else (m := 3) (n := 1) rfl rfl))).out.left some fun _ _ _ u => ⟨u.1, u.2.trans (by omega)⟩⟩
/-- A request to the oracle beside the hashes. -/
theorem request_ex (hζ : Monotone ζ) {m : Bytes} {v c n b B} (h : Ev lib v m (sized b) c n) (l : b + 3 ≤ B) : Ex lib 0 (wire (Beyond G β) g (beside g ζ)) v (call (R := Beyond G β) (.inr m))
    (sized (α := Option β) (2 ^ 17)) (.comp .ask (.pair (.num 1) c)) (n + b + 8 + toll g (b + 3) + ζ B) :=
  (Ex.from (n' := b + 3 + toll g (b + 3) + ζ B) (h.tag 1 (y := ()) (r' := fun _ w => w = code (.inr m : (Bytes ⊕ Own G) ⊕ Bytes)) fun _ u => by rw [u.1]; rfl) fun _ e => by
    have s : (code (.inr m : (Bytes ⊕ Own G) ⊕ Bytes)).size ≤ b + 3 := by have := h.bound; change 2 + (code m).size + 1 ≤ _; omega
    have := toll_mono g s; have := hζ (s.trans l)
    exact e ▸ (ask_wire (R' := Beyond G β) (.inr m)).mono (fun _ _ => id) (by
      rw [show beside g ζ (code (.inr m : (Bytes ⊕ Own G) ⊕ Bytes)) = ζ (code (.inr m : (Bytes ⊕ Own G) ⊕ Bytes)).size from if_pos rfl]; omega)).mono (fun _ _ => id) (by rw [Nat.size_one]; omega)

/-! ## Draws at the start -/
variable [hF : Fine F]
theorem seedA_made : Made 1000 fun c => ∀ (Q : Type) (R : Q → Type) (J : Port Q R) v, Ex lib 0 J v (sample (unif (Rho × Mat))) world c 4000000 :=
  ⟨_, fun Q R J v => (Sim.bind_ret (sample (unif (Rho × Mat))) ▸ Ex.mapBy (f := id) (inferInstance : Ex lib 0 J v (sample (unif (Rho × Mat))) (both (sized _) mat) _ _)
    fun a => (((⟨_, _, rfl, a.ok.1, le_rfl⟩ : Ev lib (pair v a.w) a.a.1 (sized _) (.comp .fst .snd) 3).two
      (⟨_, _, rfl, a.ok.2, le_rfl⟩ : Ev lib (pair v a.w) a.a.2 mat (.comp .snd .snd) 3).encoded).two
      (⟨_, _, rfl, a.ok.2, le_rfl⟩ : Ev lib (pair v a.w) a.a.2 mat (.comp .snd .snd) 3)).as (r' := world) fun _ ⟨_, _, e, ⟨_, _, e', x, y⟩, z⟩ => by
        subst e e'; exact ⟨by rw [x.1, y.1]; rfl, z⟩ :).mono (fun _ _ => id) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem ex_rows {J : Port Q R} {α : Type} [Fintype α] [Nonempty α] {r : Rep α} {v c n} (h : ∀ u, Ex lib 0 J u (sample (unif α)) r c n) :
    Ex lib 0 J v (sample (unif (Party F.G → α))) (table r) (times (.num F.N) (.num 0) (eachBody c)) (128 * (n + 60) + 30) :=
  have : Ex lib 0 J v (each F.G.N fun _ => sample (unif α)) (table r) _ _ := ex_every few fun j => h _
  Ex.mono (inferInstance : Ex lib 0 J v (sample (unif (Fin F.G.N → α))) (table r) _ _) (fun _ _ => id) (by have := Nat.mul_le_mul_right (n + 60) (few (F := F)); omega)
variable (F) in
theorem keys_made : Made 500 fun c => ∀ (Q : Type) (R : Q → Type) (J : Port Q R) v, Ex lib 0 J v (sample (unif (Party F.G → PairKey))) (table asCode) c 200000 :=
  ⟨_, fun Q R J v => (ex_rows fun u => (bytes_fixed 32).spec lib 0 Q R J u).mono (fun _ _ p i => (p i).1) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
variable (F) in
theorem square_made : Made 600 fun c => ∀ (Q : Type) (R : Q → Type) (J : Port Q R) v, Ex lib 0 J v (sample (unif (Party F.G → Party F.G → PairKey))) (table (table asCode)) c 26000000 :=
  ⟨_, fun Q R J v => (ex_rows fun u => (keys_made F).spec Q R J u).mono (fun _ _ => id) (by decide), Sized.out.trans (by decide +kernel)⟩
variable (F) in
theorem squared_made : Made 300 fun c => ∀ (p : Party F.G → Party F.G → PairKey) w, table (table asCode) p w → Ev lib w p asCode c 2000000 :=
  ⟨_, fun p w h => (ev_store (N := 128) few (evTable (N := 128) (hn := up_num few) (s := fun _ => asCode) (f := p) (h := fun j =>
    ev_store (N := 128) few (ev_get (Short.ev_fst h) (held_party few j))))).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
variable (F) in
theorem blank_made : Made 800 fun c => ∀ v, Ev lib v (0 : Party F.G → Party F.G → PairKey) asCode c 9000000 :=
  ⟨_, fun v => ((evTable (N := 128) (hn := up_num few) (s := fun _ => table asCode) (f := fun _ : Party F.G => (0 : Party F.G → PairKey)) (h := fun j => zeros_made.spec _)).comp
    fun w h => (squared_made F).spec _ w h).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
abbrev vkCode (F : Form) [Fine F] (r : Code) : Code := .comp .snd (.comp (firsts_made (F := F)).code (.comp .fst r))
abbrev ekCode (F : Form) [Fine F] (r : Code) : Code := .comp .snd (.comp (firsts_made (F := F)).code (.comp .snd r))
theorem ev_vk {k : Ring F} {v c n} (h : Ev lib v k ring c n) : Ev lib v k.vk (table asCode) (vkCode F c) (n + 30010) :=
  (((h.comp (r' := table keyPair) (e' := k.1) fun _ p => rd .fst 1 p.1).comp fun _ p => firsts_made.spec _ _ keyPair (2 ^ 18) (fun y w u => by
    rw [u.1]; exact ⟨rfl, size_instance _⟩) k.1 _ p).comp (c' := .snd) (m' := 1) fun _ p => rd .snd 1 fun j => (p.2 j).1).le (by omega)
theorem ev_ek {k : Ring F} {v c n} (h : Ev lib v k ring c n) : Ev lib v k.ek (table fun y u => u = code y ∧ Small y) (ekCode F c) (n + 30010) :=
  (((h.comp (r' := table kemPair) (e' := k.2) fun _ p => rd .snd 1 p.2).comp fun _ p => firsts_made.spec _ _ kemPair (2 ^ 15) (fun y w u => by
    rw [u.1]; exact ⟨rfl, u.2.1⟩) k.2 _ p).comp (c' := .snd) (m' := 1) fun _ p => rd .snd 1 fun j =>
      ⟨(p.2 j).1, ((congrArg Val.size (p.2 j).1).symm.trans_le (p.2 j).2 :)⟩).le (by omega)
abbrev seat (a vk ek own p rest : Code) : Code := .pair a (.pair vk (.pair ek (.pair own (.pair p (.pair rest (.num 0))))))
omit hF in
theorem ev_seat {κ : Type} {V : Rep κ} {e : Env F κ} {v c₀ c₁ c₂ c₃ c₄ c₅ n₀ n₁ n₂ n₃ n₄ n₅} (h₀ : Ev lib v e.a world c₀ n₀) (h₁ : Ev lib v e.vk (table asCode) c₁ n₁)
    (h₂ : Ev lib v e.ek (table fun y u => u = code y ∧ Small y) c₂ n₂) (h₃ : Ev lib v e.own (table asCode) c₃ n₃) (h₄ : Ev lib v e.p asCode c₄ n₄) (h₅ : Ev lib v e.rest V c₅ n₅) :
    Ev lib v e (Seated V) (seat c₀ c₁ c₂ c₃ c₄ c₅) (n₀ + n₁ + n₂ + n₃ + n₄ + n₅ + 7) :=
  ((h₀.two (h₁.two (h₂.two (h₃.two (h₄.two (h₅.two ev_nil)))))).as fun _ ⟨_, _, e₀, a₀, _, _, e₁, a₁, _, _, e₂, a₂, _, _, e₃, a₃, _, _, e₄, a₄, _, _, e₅, a₅, _⟩ => by
    subst e₀ e₁ e₂ e₃ e₄ e₅; exact ⟨a₀, a₁, a₂, a₃, a₄, a₅⟩).le (by omega)
/-- The steps with the keys of a ring, which `rc` reads from the state. -/
theorem uses_ring (kit : KitCode F) {J : Port Q R} {lo : Lo F R} {ask rc : Code} {t W j : ℕ} (a : Asking J lo ask g) (ht : F.kit.Within (price g) t) {k : Ring F} {z u : Val}
    (hr : run lib rc z = pure (u, j)) (hj : j ≤ 20) (hk : ring k u) : let use := useCode F (signCode F.L hF.out.2.2.2.2).code rc (lookBy ask); let ex : Extra F R := fun x => (k.use x).via fun y => lo (.inl y)
    (∀ i m, (code m).size ≤ big W + 2 ^ 12 → Ex lib 0 J (pair (code (.sign i m : Ext F.G F.kit.kem)) z) (ex (.sign i m)) (sized (2 ^ 17)) use (signFee (price g) F.L (big W + 2 ^ 12) + 80)) ∧
    (∀ h i j e, Small e → Ex lib 0 J (pair (encIn i j e) z) (ex (.encaps h i j e)) (fun r z => z = code (α := Bytes × PairKey) r ∧ Small r.1) use (t + 100)) ∧
    ∀ h i j c, Small c → Ex lib 0 J (pair (decIn j c) z) (ex (.decaps h i j c)) (asCode (α := PairKey)) use (t + 100) :=
  have γ : 16 ≤ price g := by unfold price; omega
  have l y := (look_ex a y z).mono (fun _ _ => id) (show _ ≤ toll (price g) ((code y).size + 2) - 16 by omega)
  ⟨fun i m h => (sign_ex γ l hr hj hk i m h).mono (fun _ _ => sized_le (by decide)) le_rfl, fun b i j e h => encaps_ex γ l kit ht _ b i j e h,
    fun b i j c h => decaps_ex γ l hr hj hk kit ht _ b i j c h⟩
theorem ring_made (kit : KitCode F) (ask : Code) : Made (F.kit.gen.size + ask.size + 9410) fun c => ∀ (Q : Type) (R : Q → Type) (J : Port Q R) (lo : Lo F R) g t v, Asking J lo ask g →
    F.kit.Within (price g) t → Ex lib 0 J v (drawRing F fun y => lo (.inl y)) ring c (F.N * (2 ^ 30 + t) + 200) := by
  obtain ⟨draw, s, drawn⟩ := ring_drawn kit (lookBy ask)
  exact ⟨draw, fun Q R J lo g t v a ht => (drawn _ _ _ (price g) t v _ (by unfold price; omega) ht fun y => (look_ex a y v).mono (fun _ _ => id) (by omega)).mono (fun _ _ => id) (by
    have := Nat.mul_le_mul_left F.N (show 2 ^ 29 + t + 400 ≤ 2 ^ 30 + t by omega); omega), s.trans (by simp only [Code.size, Nat.size_zero]; omega)⟩
end Cost.Flurry.Honest
