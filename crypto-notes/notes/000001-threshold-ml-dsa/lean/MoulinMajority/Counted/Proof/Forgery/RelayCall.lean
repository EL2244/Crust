import Cost.Proof.StepPick
import MoulinMajority.Counted.Proof.Forgery.RelayRep
import MoulinMajority.Counted.Proof.Programs.RelayCall
import MoulinMajority.Proof.LinkDeferTabs
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option exponentiation.threshold 400
namespace MoulinMajority.Counted.Programs.Relay.Whole
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open MoulinMajority.Counted.Programs.Safe MoulinMajority.Safe
open scoped ENNReal
variable {G : Setup} {E : Library} {δ : ℝ≥0∞} {v w : Val} {c c' c'' c₃ : Code}
  {a : Past} {b b' b'' j n m m' m'' m₃ B f : ℕ} {t : Shelf G}

variable {i : Bool} {D : ℕ}
theorem own_made (i : Bool) : Made 100 fun g => ∀ (G : Setup) E δ D f a j n b (t : Shelf G) (x : Key) w u, shelf a j n t w → sized b x u → b + 7 ≤ D →
    Cost.Ex E δ (near i D f) (pair w u) (t.own x) (flow i) g (3 * b + f + 100) := by
  apply Exists.intro; refine ⟨fun G E δ D f a j n b t x w u h h' l => ?_, ?_⟩
  · have : Has _ t w := ⟨h⟩; have : Has _ x u := ⟨h'⟩
    apply exLe
    · apply Ex.caseOption (fun o : Option Stream => o.elim (Shelf.cell (2, x)) pure) inferInstance
      · exact ex_cell (b := b + 4) ((ev_snd h').tag 2 fun _ g => ⟨by rw [g.1]; rfl, by have := g.2; change 3 + _ + 1 ≤ _; omega⟩) l
      · exact fun z => exPure ((ev_snd z.ok).as fun _ => flow_of)
    · norm_num [size_lit]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem ex_own {x : Key} (h : Ev E v t (shelf a j n) c m) (h' : Ev E v x (sized b) c' m') (l : b + 7 ≤ D) :
    Cost.Ex E δ (near i D f) v (t.own x) (flow i) (.comp (own_made i).code (.pair c c')) (m + m' + 1 + (3 * b + f + 100) + 1) :=
  Ex.from (h.two h') fun _ ⟨_, _, e, g, g'⟩ => e ▸ (own_made i).spec G E δ D f a j n b t x _ _ g g' l
theorem nameOf_take (x y : Bytes) : t.nameOf x y = t.nameOf x (y.take 67) := by
  simp only [Shelf.nameOf, List.take_take, List.drop_take]; rfl
theorem askG_made (i : Bool) : Made 1000 fun g => ∀ (G : Setup) E δ D f a j n b b' (t : Shelf G) (x y : Bytes) w u u', shelf a j n t w → sized b x u →
    sized b' y u' → b + b' + 320 ≤ D → Cost.Ex E δ (near i D f) (pair (pair w u) u') (t.ask (.g x y)) (flow i) g (14 * (b + b') + 18 * wd b' + f + 2 ^ 14) := by
  apply Exists.intro; refine ⟨fun G E δ D f a j n b b' t x y w u u' h h' h'' l => ?_, ?_⟩
  · have : Has _ t w := ⟨h⟩; have : Has _ x u := ⟨h'⟩; have : Has _ y u' := ⟨h''⟩
    apply exLe
    · apply Ex.caseOption (r := sized 301) (fun o : Option ℕ => o.elim (Shelf.pub (.g x y)) fun c => t.own (c, x, y.drop 67))
        (nameOf_take x y ▸ Byte.ev_let (f := t.nameOf x) (inferInstance : Ev E _ (y.take 67) _ _ _) fun z => by unfold Shelf.nameOf; exact evSub)
      · exact ex_pub inferInstance (by omega)
      · exact fun z => ex_own inferInstance Ev.wantCode (by omega)
    · generalize wd b' = s; norm_num [size_lit, wd_eq]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem ex_askG {x y : Bytes} (h : Ev E v t (shelf a j n) c m) (h' : Ev E v x (sized b) c' m') (h'' : Ev E v y (sized b') c'' m'')
    (l : b + b' + 320 ≤ D) : Cost.Ex E δ (near i D f) v (t.ask (.g x y)) (flow i) (.comp (askG_made i).code (.pair (.pair c c') c''))
      (m + m' + 1 + m'' + 1 + (14 * (b + b') + 18 * wd b' + f + 2 ^ 14) + 1) :=
  Ex.from ((h.two h').two h'') fun _ ⟨_, _, e, ⟨_, _, e', g, g'⟩, g''⟩ => e ▸ e' ▸ (askG_made i).spec G E δ D f a j n b b' t x y _ _ _ g g' g'' l
theorem ask_made : Made 1200 fun g => ∀ (G : Setup) E δ f a j n (t : Shelf G) (x : Fun) u w, sized (2 ^ 14) x u → shelf a j n t w →
    Cost.Ex E δ (near true (2 ^ 15) f) (pair u w) (t.ask x) (funReply x) g (f + 2 ^ 19) := by
  refine ⟨Cost.pick (.comp .fst .fst) [evenCode true (.pair (.num 0) .fst), .comp (askG_made true).code (.pair (.pair .snd
    (.comp .fst (.comp .snd .fst))) (.comp .snd (.comp .snd .fst))), evenCode true (.pair (.num 0) .fst)] 0,
    fun G E δ f a j n t x u w h h' => ?_, Sized.out.trans (by decide +kernel)⟩
  have X : Ev E (pair u w) x (sized (2 ^ 14)) .fst 1 := ⟨_, _, rfl, h, le_rfl⟩
  obtain ⟨rfl, l⟩ := h
  rcases x with y | ⟨x, y⟩ | ⟨x, y, z⟩
  · exact exLe (Ex.pick (k := 0) rfl rfl (ex_pub X (by omega))) (by norm_num; omega)
  · have l : (code x).size + (code y).size + 1 ≤ 2 ^ 14 := (le_pair l).2
    exact exLe (Ex.pick (k := 1) rfl rfl (ex_askG (b := (code x).size) (b' := (code y).size) (m' := 5) (m'' := 5) (ev_snd h') ⟨_, _, rfl, ⟨rfl, le_rfl⟩, le_rfl⟩
      ⟨_, _, rfl, ⟨rfl, le_rfl⟩, le_rfl⟩ (by omega))) (by
      have : wd (code y).size ≤ 16 := wd_eq _ ▸ size_lt.2 (by omega)
      norm_num; omega)
  · exact exLe (Ex.pick (k := 2) rfl rfl (ex_pub X (by omega))) (by norm_num [size_lit]; omega)
theorem gAt_made (i : Bool) : Made 2000 fun g => ∀ (G : Setup) E δ D f a j n b (t : Shelf G) (e : ℕ ⊕ Bytes) (x : Bytes) (y : List Bytes) w u₁ u₂ u₃,
    shelf a j n t w → secret e u₁ → sized 200 x u₂ → sized b (encode y) u₃ → b + 1200 ≤ D → b < 2 ^ 291 →
    Cost.Ex E δ (near i D f) (pair (pair (pair w u₁) u₂) u₃) (t.gAt e x y) (flow i) g (16 * b + f + 2 ^ 18) := by
  apply Exists.intro; refine ⟨fun G E δ D f a j n b t e x y w u₁ u₂ u₃ h₀ h₁ h₂ h₃ l l' => ?_, ?_⟩
  · have s (z : Bytes) : encode (z :: y) = encode [z] ++ encode y := Linking.Defer.encode_append [z] y
    rw [show t.gAt e x y = e.elim (fun c => t.own (c, x, encode y)) fun z => t.ask (.g x (encode [z] ++ encode y)) by cases e; exacts [rfl, congrArg (β := Sp Stream) (fun y => t.ask (.g x y)) (s _)]]
    clear s; generalize encode y = y at *
    have : Has _ t w := ⟨h₀⟩; have : Has _ e u₁ := ⟨h₁⟩; have : Has _ x u₂ := ⟨h₂⟩; have : Has _ y u₃ := ⟨h₃⟩
    apply exLe
    · apply Ex.caseSum (fun e : ℕ ⊕ Bytes => e.elim (fun c => t.own (c, x, y)) fun z => t.ask (.g x (encode [z] ++ y))) inferInstance
      · exact fun z => ex_own inferInstance Ev.wantCode (by omega)
      · exact fun z => ex_askG (b' := b + 600) inferInstance inferInstance (evCode (by norm_num [wd_eq, size_lit]; omega)) (by omega)
    · have : wd (b + 600) ≤ 293 := by rw [wd_eq]; exact size_le_of_lt (d := 292) (by omega)
      clear * - this; norm_num [size_lit, wd_eq] at *; omega
  · exact Sized.out.trans (by decide +kernel)
theorem ex_gAt {e : ℕ ⊕ Bytes} {x : Bytes} {y : List Bytes} (h : Ev E v t (shelf a j n) c m) (h' : Ev E v e secret c' m')
    (h'' : Ev E v x (sized 200) c'' m'') (h₃ : Ev E v (encode y) (sized b) c₃ m₃) (l : b + 1200 ≤ D) (l' : b < 2 ^ 291) :
    Cost.Ex E δ (near i D f) v (t.gAt e x y) (flow i) (.comp (gAt_made i).code (.pair (.pair (.pair c c') c'') c₃))
           (m + m' + 1 + m'' + 1 + m₃ + 1 + (16 * b + f + 2 ^ 18) + 1) :=
  Ex.from (((h.two h').two h'').two h₃) fun _ ⟨_, _, e₃, ⟨_, _, e₂, ⟨_, _, e₁, g₀, g₁⟩, g₂⟩, g₃⟩ =>
    e₃ ▸ e₂ ▸ e₁ ▸ (gAt_made i).spec G E δ D f a j n b t e x y _ _ _ _ g₀ g₁ g₂ g₃ l l'
end MoulinMajority.Counted.Programs.Relay.Whole
