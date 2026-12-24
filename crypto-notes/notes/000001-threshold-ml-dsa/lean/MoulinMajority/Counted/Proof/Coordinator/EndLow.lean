import Cost.Proof.Wire
import MoulinMajority.Counted.Proof.Coordinator.Rep
import MoulinMajority.Counted.Proof.Programs.SafeUnder
import MoulinMajority.Counted.Proof.Programs.WireMonad
open Cost MoulinMajority.ByteBlame
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 100000
set_option exponentiation.threshold 400
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Cheaters
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Programs
open Cost.Data (code)
open Moulin.Proof.Box (X)
variable {G : Setup} {α γ ι : Type}

abbrev Acts (G : Setup) := Prog (ByteMove G) ByteMove.Reply
def onLow (p : Acts G α) : ByteBlame.Coordinator G α := fun s => (·, s) <$> p.via fun x => .ask (.inl x) .ret
def gLow (w : String) (y : List Bytes) : Acts G Stream := call (ByteMove.fn (.g (label w) (encode y)))
def hashLow (w : String) (y : List Bytes) : Acts G Bytes := List.ofFn <$> call (ByteMove.fn (.hash (encode (label w :: y))))
def oraLow (p : X α) : Acts G α := p.via fun z => call (ByteMove.ora z)

theorem onLow_pure (a : α) : onLow (pure a : Acts G α) = pure a := rfl
theorem onLow_bind (p : Acts G α) (f : α → Acts G γ) : onLow (p >>= f) = onLow p >>= fun a => onLow (f a) := by
  funext s
  change ((p.bind f).via _).bind _ = ((p.via _).bind _).bind _
  rw [Cost.via_bind, bind_bind, bind_bind]; rfl
theorem onLow_map (f : α → γ) (p : Acts G α) : onLow (f <$> p) = f <$> onLow p := by
  rw [← bind_pure_comp, onLow_bind, ← bind_pure_comp]; rfl
theorem onLow_seq {f : Acts G (α → γ)} (p : Acts G α) : onLow (f <*> p) = onLow f <*> onLow p := by
  simp only [seq_eq_bind_map, onLow_bind, onLow_map]
theorem onLow_ite (P : Prop) (d : Decidable P) (p q : Acts G α) : onLow (@ite _ P d p q) = @ite _ P d (onLow p) (onLow q) := by
  split_ifs <;> rfl
theorem onLow_elim (o : Option γ) (p : Acts G α) (f : γ → Acts G α) : onLow (o.elim p f) = o.elim (onLow p) fun b => onLow (f b) := by
  cases o <;> rfl
theorem onLow_mapM (f : α → Acts G γ) : ∀ l : List α, onLow (l.mapM f) = l.mapM fun a => onLow (f a)
  | [] => rfl
  | a :: l => by simp only [List.mapM_cons, onLow_bind, onLow_mapM f l, onLow_pure]
theorem onLow_filterM (f : α → Acts G Bool) (l : List α) : onLow (l.filterM f) = l.filterM fun a => onLow (f a) := by
  rw [filterM_eq, filterM_eq, onLow_map, onLow_mapM]
theorem onLow_anyM (f : α → Acts G Bool) : ∀ l : List α, onLow (l.anyM f) = l.anyM fun a => onLow (f a)
  | [] => rfl
  | a :: l => by
    rw [List.anyM, List.anyM, onLow_bind]
    refine congrArg _ (funext fun b => ?_)
    cases b
    exacts [onLow_anyM f l, rfl]
theorem onLow_each : ∀ (n : ℕ) (f : Fin n → Acts G α), onLow (each n f) = each n fun i => onLow (f i)
  | 0, _ => rfl
  | n + 1, f => by simp only [each, onLow_bind, onLow_each n, onLow_pure]
theorem gAt_eq (w : String) (y : List Bytes) : gAt (G := G) w y = onLow (gLow w y) := rfl
theorem hashAt_eq (w : String) (y : List Bytes) : hashAt (G := G) w y = onLow (hashLow w y) := rfl
theorem drawn_eq (n : ℕ) : ByteBlame.drawn (G := G) n = onLow (fresh n) := rfl
theorem oracles_eq (p : X α) : ByteBlame.oracles (G := G) p = onLow (oraLow p) := by
  funext s; unfold ByteBlame.oracles onLow oraLow; rw [Cost.via_via]; rfl

variable {Q : Type} {R : Q → Type} {J : Port Q R} {E : Library} {δ : ENNReal} {φ : Fees} {v : Val} {c c' : Code} {a m m' n β : ℕ}
open MoulinMajority.Counted.Programs.Safe (exLe asked evPair exMap exMapM exAs exIte exPure)
abbrev fnCode (c : Code) : Code := .comp .ask (.pair (.num 0) (.pair (.num 1) c))
theorem exFn {f : Fun} (h : Ev E v f (sized a) c m) (e : realCall β (.fn f : ByteMove G) (pair (num 0) (code (.fn f : ByteMove G)))) :
    Cost.Ex E δ (wiredPort β φ) v (call (ByteMove.fn f : ByteMove G)) (funReply f) (fnCode c) (m + a + realFee φ (.fn f : ByteMove G) + 12) :=
  exLe (Safe.asked (J := wiredPort β φ) (x := .fn f) (s := a + 5) (f := realFee φ (.fn f : ByteMove G))
    (evPair (ev_num 0 1) (evPair (ev_num 1 2) h)) fun _ p => ⟨⟨_, rfl, p.1 ▸ e, by rw [p.1]; simp [code, Val.fst, ByteMove.isOra]⟩,
      p.2.trans (by omega), le_rfl⟩) (by omega)
theorem g_made : Made 700 fun g => ∀ (G : Setup) E δ β φ (s : String) (l : List Bytes) u w, named s u → many (sized 1600) 8 l w →
    Cost.Ex E δ (wiredPort (G := G) β φ) (pair u w) (gLow s l) stream g (2 ^ 24 + φ.sec) := by
  apply Exists.intro; refine ⟨fun G E δ β φ s l u w h h' => ?_, ?_⟩
  · have : Has named s u := ⟨h⟩
    have : Has (many (sized 1600) 8) l w := ⟨h'⟩
    have A : Ev E (pair u w) (Fun.g (label s) (encode l)) (sized 16000) _ _ :=
      (Ev.wantCode (e := ((1 : ℕ), label s, encode l))).as fun _ p => ⟨p.1, p.2.trans (by norm_num [wd_eq, Safe.size_lit])⟩
    refine exLe (exFn A ⟨rfl, ?_⟩) (by norm_num [wd_eq, Safe.size_lit, realFee]; omega)
    obtain ⟨_, _, -, p, -⟩ := A.out
    have := p.1 ▸ p.2
    change Nat.size 1 + 1 + (code (Fun.g (label s) (encode l))).size + 1 ≤ _
    rw [Nat.size_one]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem exG {s : String} {l : List Bytes} {b k : ℕ} (h : Ev E v s named c m) (h' : Ev E v l (many (sized b) k) c' m')
    (e : b ≤ 1600 ∧ k ≤ 8 := by norm_num) : Cost.Ex E δ (wiredPort (G := G) β φ) v (gLow s l) stream (.comp g_made.code (.pair c c'))
      (m + m' + 2 ^ 24 + φ.sec + 2) := by
  obtain ⟨x, y, j, e₁, p, q, e₂⟩ := evTwice h h'
  exact exLe ((g_made.spec G E δ β φ s l x y p (many_mono (fun _ _ => sized_le e.1) q (q.1.trans e.2))).after e₁) (by omega)
theorem exHash {s : String} {l : List Bytes} (h : Ev E v (encode (label s :: l)) (sized a) c m) (e : a + 8 ≤ big β) :
    Cost.Ex E δ (wiredPort (G := G) β φ) v (hashLow s l) (fun y w => sized 520 y w ∧ y.length = 64) (fnCode (.pair (.num 0) c))
           (m + a + φ.ora + 20) := by
  have A : Ev E v (Fun.hash (encode (label s :: l))) (sized (1 + a + 1)) _ _ := (evPair (ev_num 0 1) h).as fun _ => id
  have B := exFn (G := G) (δ := δ) (φ := φ) (β := β) A ⟨rfl, by
    obtain ⟨_, _, -, p, -⟩ := A.out
    have := p.1 ▸ p.2
    change Nat.size 1 + 1 + (code (Fun.hash (encode (label s :: l)))).size + 1 ≤ _
    rw [Nat.size_one]; omega⟩
  exact ⟨B.out.left _ fun _ _ _ p => ⟨⟨p.1, List.length_ofFn⟩, by have := p.2; simp only [realFee] at this; omega⟩⟩
theorem anyM_fold (f : α → Prog Q R Bool) (l : List α) : l.anyM f = l.foldlM (fun b x => if b = true then pure true else f x) false := by
  have t : ∀ l : List α, l.foldlM (fun b x => if b = true then pure true else f x) true = (pure true : Prog Q R Bool) := fun l => by
    induction l with
    | nil => rfl
    | cons x l ih => rw [List.foldlM_cons, if_pos rfl, pure_bind, ih]
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.anyM, List.foldlM_cons, if_neg (by simp)]
    refine congrArg _ (funext fun b => ?_)
    cases b
    exacts [ih, (t l).symm]
variable {l : List α} {r : Cost.Rep α}
theorem exAnyM {f : α → Prog Q R Bool} (h : Ev E v l (many r n) c m) (h' : ∀ z : Cost.Held r, Cost.Ex E δ J (pair v z.w) (f z.a) (sized 2) c' m') :
    Cost.Ex E δ J v (l.anyM f) (sized 2) (foldCode c (.num 0) (.ite (.comp .snd .fst) (.num 1) (atCell c')))
           (m + n * (m' + n.size + 35) + 17) :=
  exAs _ (anyM_fold f l) (exLe (Ex.fold (fun _ => sized 2) (n'' := m' + 12) h inferInstance fun i _ y z =>
    exLe (exIte (m := 2) (m' := m' + 5 + 1) ((Ev.soFar y.ok).as (r' := sized 2) fun _ p => ⟨p.1.trans (code_bool _), p.2⟩)
      (fun _ => exPure inferInstance) fun _ => (h' z).after rfl) (by omega)) (by ring_nf; omega))
theorem many_mem {w : Val} (h : many r n l w) : many (fun x u => r x u ∧ x ∈ l) n l w := (many_imp h fun x hx u g => ⟨g, hx⟩).le h.1
theorem exAll {f : α → Prog Q R γ} {r' : Cost.Rep γ} (h : Ev E v l (many r n) c m)
    (h' : ∀ z : Cost.Held r, z.a ∈ l → Cost.Ex E δ J (pair v z.w) (f z.a) r' c' m') : Cost.Ex E δ J v (l.mapM f) (many r' n)
      (.comp (walk .snd (.num 0) (.pair .snd (.comp .snd .fst))) (.pair .id (foldCode c (.num 0) (consIn c'))))
      (m + n * (m' + 2 * n.size + 61) + 40) :=
  exMapM (r := fun x u => r x u ∧ x ∈ l) (h.as fun _ => many_mem) fun z => h' ⟨z.a, z.w, z.ok.1⟩ z.ok.2
theorem filterM_keep (f : α → Prog Q R Bool) (l : List α) :
    l.filterM f = (fun y => (y.filter (·.2)).map (·.1)) <$> l.mapM fun x => (x, ·) <$> f x := by
  have e : ∀ l : List α, l.mapM (fun x => (x, ·) <$> f x) = (l.zip ·) <$> l.mapM f := fun l => by
    induction l with
    | nil => rfl
    | cons x l ih => simp [List.mapM_cons, ih]
  rw [filterM_eq, e, Functor.map_map]
theorem filterM_made : Made 300 fun g => ∀ (α : Type) E v (r : Cost.Rep α) n (z : Cost.Held (many (Cost.both r (sized (α := Bool) 2)) n)),
    Ev E (pair v z.w) ((z.a.filter (·.2)).map (·.1)) (many r n) g (n * (4 * n.size + 150) + 80) :=
  ⟨_, fun α E v r n z => Ev.want.le (by norm_num; ring_nf; omega), Sized.out.trans (by decide +kernel)⟩
theorem exFilterM {f : α → Prog Q R Bool} (h : Ev E v l (many r n) c m)
    (h' : ∀ z : Cost.Held r, z.a ∈ l → Cost.Ex E δ J (pair v z.w) (f z.a) (sized 2) c' m') :
    Cost.Ex E δ J v (l.filterM f) (many (fun x u => r x u ∧ x ∈ l) n) (.comp filterM_made.code (.pair .id
           (.comp (walk .snd (.num 0) (.pair .snd (.comp .snd .fst))) (.pair .id (foldCode c (.num 0)
             (consIn (.comp (.pair (.comp .snd .fst) .snd) (.pair .id c'))))))))
           (m + n * (m' + 6 * n.size + 220) + 123) :=
  exAs _ (filterM_keep f l) (exLe (exMap (exAll (m' := m' + 5 + 3) h fun z e => exMap (h' z e) fun y =>
    ⟨_, _, rfl, ⟨⟨z.ok, e⟩, y.ok⟩, le_rfl⟩) (filterM_made.spec α E v _ n)) (by ring_nf; omega))
end MoulinMajority.Counted.Cheaters
