import OutsideTables.Proof.Honest.Wire.Host

/-! # The five actions on messages meet their claims -/
noncomputable section
namespace OutsideTables.Wire.Calm
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Name Item Fp Plus)
open OutsideTables.Honest
variable {p : Profile} {R : Rings p} (H : Bytes → Out) (g : Tables R) (C C' : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ) (key : Key)
  (I : MoulinTables.Vault p.helpers) (v : Choices p) (T : Tally R) (y₀ : Name → Pair)

/-- The true sums under Open. -/
def openedAt (l : Listing p) (i : ℕ) (π : Pick) : R.L × R.K := let G := g (.guards (l.at i).kit)
  (-G.1.1, (g .locks).2 * (1 + bitAt I (l.at i).kit (number key I l i π)) - G.2.1)
def world : World p (Bytes ⊕ Move R) (Two (fun _ => Out) Move.Reply) (State R) (Fp × R.L × R.K) where
  host := host H g C C' Cs cap key
  book s := s.book
  shifts s := s.1.2.shifts
  Inv s := s.1.2.items = I ∧ s.2 = y₀ ∧ ∀ j ∈ v.signers \ Cs, s.book.kept j 0 = T.sealed
  Along l _ held _ _ := ∀ k π x, held[k]? = some (π, x) → x = (number key I l k π, openedAt g key I l k π)
/-- The vault and the note stay, and the messages so far are the true ones under `l`. -/
def Sent (s : State R) (l : Label R) (d : List p.Holder) (out : List (Option (Message R))) (t : State R) : Prop :=
  t.1.2 = s.1.2 ∧ t.2 = s.2 ∧ out = d.map fun j => some ⟨l, sendAt g C Cs j l⟩
def Still' {α : Type} (s : State R) (_ : List p.Holder) (_ : List α) (t : State R) : Prop := t.1.2 = s.1.2 ∧ t.2 = s.2

variable {H g C C' Cs cap key I v T y₀} {u : p.Helper → Fin p.most → Pair} {ε ε' : ℝ} {l : Listing p} {e : Seeds p} {s : State R} {B₀ : Book p}
theorem Sent.put {L : Label R} {d out t j} (h : Sent g C Cs s L d out t) (B : Book p) :
    Sent g C Cs s L (d ++ [j]) (out ++ [some ⟨L, sendAt g C Cs j L⟩]) (t.put B t.1.2) := ⟨h.1, h.2.1, by simp [h.2.2]⟩
theorem inside (hl : OfBatch v T.sealed l) {i : ℕ} (hi : i < l.positions.length) : Inside v (l.at i) := by
  rw [at_index hi]; exact hl.2.2 _ (List.getElem_mem hi)
theorem inv_of {t : State R} (i : (world H g C C' Cs cap key I v T y₀).Inv s) (a : t.1.2 = s.1.2) (b : t.2 = s.2) (f : Frame B₀ s.book) (f' : Frame B₀ t.book) :
    (world H g C C' Cs cap key I v T y₀).Inv t := ⟨a ▸ i.1, b ▸ i.2.1, fun j hj => by rw [f'.kept, ← f.kept]; exact i.2.2 j hj⟩
theorem each_oracle {β : Type} {n : ℕ} {f : Fin n → Player R β} {out : Fin n → β}
    (h : ∀ i, All (host H g C C' Cs cap key) (f i) s fun r t => r = out i ∧ t = s) : All (host H g C C' Cs cap key) (each n f) s fun r t => r = out ∧ t = s :=
  (All.each (Inv := (· = s)) (out := fun i x => x = out i) (fun i _ e => by subst e; exact (h i).mono fun _ _ k => ⟨k.2, k.1⟩) rfl).mono fun _ _ k => ⟨funext k.2, k.1⟩

variable (h : Faithful g C C' Cs key I v T u) (fit : v.order.Fits) (fine : Fine C C' Cs R ε ε') (hl : OfBatch v T.sealed l)
include h fit fine hl
theorem meets_list (i : (world H g C C' Cs cap key I v T y₀).Inv s) (rd : Ready key Cs l s.book) :
    All (host H g C C' Cs cap key) ((T.hands C Cs v).list l) s fun e t => (world H g C C' Cs cap key I v T y₀).Inv t ∧ t.1.2.shifts = s.1.2.shifts ∧
      l.msg ∈ t.book.signed ∧ Phase key I Cs l e [] 0 s.book t.book := by
  refine (round_list (book := State.book) (G := fun d out t => Sent g C Cs s (.list l) d out t ∧ (∀ j ∈ d, .list l ∈ t.book.called j) ∧
    ((d ≠ [] ∧ ∀ j ∈ l.signers \ Cs, j ∈ d) → l.msg ∈ t.book.signed)) rd (fun d j rest out t e k fr li => ?_) ⟨⟨rfl, rfl, rfl⟩, by simp, by simp⟩).bind fun out t k => ?_
  · refine All.map (all_call (fr.key.trans rd.key) (by trivial) fun z hz => ?_)
    rw [act_list li] at hz
    have called (B : Book p) (hB : B.called = (listed l t.book j).called) : ∀ j' ∈ d ++ [j], .list l ∈ B.called j' := fun j' hj' => by
      rw [hB]
      by_cases c : j' = j
      · subst c; simp [listed, Book.calls]
      · simpa [listed, Book.calls, Book.put, Book.setMarks, c] using k.2.1 j' (by simpa [c] using hj')
    have m (B : Book p) (hB : B.lists = (listed l t.book j).lists) (r) : messageAt g C Cs B 0
        (.list j l.coin l.msg (l.positions.map fun x => (x.attempt, x.kit)) none) (some r) = some ⟨.list l, sendAt g C Cs j (.list l)⟩ := by
      show Option.map _ (Option.map _ (B.lists j l.coin)) = _
      simp [hB, listed, Book.calls, Book.put]
    split_ifs at hz with ag
    · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hz
      rw [law_vault] at hy
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 hy
      dsimp only
      rw [m _ (by rfl)]
      exact ⟨⟨k.1.put _, called _ rfl, fun _ => by simp [State.put]⟩, rfl, List.subset_cons_self _ _⟩
    · rw [mem_lawWith_pure.1 hz]
      dsimp only
      rw [m _ rfl]
      exact ⟨⟨k.1.put _, called _ rfl, fun c => absurd (fun j' hj' => called _ rfl j' (c.2 j' hj')) ag⟩, .refl _⟩
  obtain ⟨⟨⟨a, b, rfl⟩, -, sg⟩, fr, mem⟩ := k
  replace sg := sg ⟨by simpa using rd.some.ne_empty, fun j hj => mem_toList.2 hj⟩
  dsimp only
  erw [h.total fit fine (l := .list l) hl.1 (inside hl (List.length_pos_iff.2 rd.form.1))]
  refine (round_seeds (key := key) (I := I) (B₀ := s.book) (book := State.book) (G := fun d out w => Still' t d out w ∧ l.msg ∈ w.book.signed)
    (fun d j rest out w _ k fr' li => ?_) ⟨⟨rfl, rfl⟩, sg⟩ fr mem).bind fun _ w k => .pure ⟨inv_of i (k.1.1.1.trans a) (k.1.1.2.trans b) (.refl _) k.2.1,
      by rw [k.1.1.1, a], k.1.2, k.2⟩
  refine (all_seeds (fr'.key.trans rd.key) li (funext fun t => ?_) fun _ => act_seeds li).mono fun _ _ x => x ▸ ⟨⟨k.1, k.2⟩, .refl _⟩
  obtain ⟨c, hc, e₁, e₂⟩ := hl.2.1
  show _ = l.sealed t
  rw [e₂, h.seal fit hc t, ← e₁]
  refine congrArg (fun x => (g (.oracle (.commit l.coin (p.keeper (.coin l.coin) t) x)) : Long)) (ite_congr rfl (fun _ => rfl) fun c => ?_)
  exact congrArg (· + T.ν.seed l.coin (p.keeper (.coin l.coin) t)) (if_neg c)
theorem meets_ahead {picks : List Pick} {i : ℕ} {y : Plus} {π : Pick} (iv : (world H g C C' Cs cap key I v T y₀).Inv s) (rd : Ready key Cs l B₀)
    (ph : Phase key I Cs l e picks i B₀ s.book) (hi : i ≤ picks.length) (lt : picks.length < l.positions.length)
    (hy : s.1.2.shifts (e, l, picks.length) = some y) (hπ : pickAt H key l picks.length y = some π) :
    All (host H g C C' Cs cap key) ((T.hands C Cs v).ahead l picks.length π) s fun x t => (world H g C C' Cs cap key I v T y₀).Inv t ∧
      t.1.2.shifts = s.1.2.shifts ∧ Phase key I Cs l e (picks ++ [π]) i B₀ t.book ∧
      x = (number key I l picks.length π, openedAt g key I l picks.length π) := by
  refine (round_mask (π := π) (book := State.book) (G := Sent g C Cs s (.mask l picks.length π)) rd.form.2.2 hi lt (fun d j rest out t _ k fr li => ?_)
    ⟨rfl, rfl, rfl⟩ ph).bind fun out t k => ?_
  · refine All.map (all_call (fr.key.trans rd.key) (by trivial) fun z hz => ?_)
    obtain ⟨a, b⟩ := mask_mem (wired_keeper H key) li le_rfl lt (by rw [k.1]; exact hy) hπ z hz
    have m (B : Book p) (hB : B.lists = (withMask key I l e picks π picks.length i i t.book j).lists) (r) :
        messageAt g C Cs B 0 (.mask j l.coin picks.length) (some r) = some ⟨.mask l picks.length π, sendAt g C Cs j (.mask l picks.length π)⟩ := by
      simp [messageAt, sends, hB, withMask, Book.calls, Book.put, openAt]
    rw [a]
    rcases b with ⟨b, -⟩ | ⟨c, -, d', -, b⟩ <;> rw [b]
    · exact ⟨m _ rfl _ ▸ k.put _, .refl _⟩
    · dsimp only
      rw [m _ (by rfl)]; exact ⟨k.put _, .note ..⟩
  obtain ⟨⟨a, b, rfl⟩, at'⟩ := k
  dsimp only
  erw [(h.total fit fine (l := .mask l picks.length π) hl.1 (inside hl lt)).trans (term_mask fit (inside hl lt) _ _)]
  refine All.map (All.map ((round_open (book := State.book) (G := Sent g C Cs t (.open l picks.length π (number key I l picks.length π)))
    (fun d j rest out w _ k fr li => ?_) ⟨rfl, rfl, rfl⟩ at').mono fun out w k => ?_))
  · refine All.map (all_call (fr.key.trans rd.key) (by trivial) fun z hz => ?_)
    rw [act_open li (by simp)] at hz
    rw [mem_lawWith_pure.1 hz]
    have m : messageAt g C Cs (told key I l e (picks ++ [π]) picks.length i i w.book j) 0 (.open j l.coin picks.length (number key I l picks.length π)) True =
        some ⟨.open l picks.length π (number key I l picks.length π), sendAt g C Cs j (.open l picks.length π (number key I l picks.length π))⟩ := by
      simp [messageAt, sends, told, Book.put, openAt]
    exact ⟨m ▸ k.put _, .refl _⟩
  · obtain ⟨⟨a', b', rfl⟩, ph'⟩ := k
    refine ⟨inv_of iv (a'.trans a) (b'.trans b) ph.1 ph'.1, by rw [a', a], ph', Prod.ext rfl ?_⟩
    exact (h.total fit fine (l := .open l picks.length π _) hl.1 (inside hl lt)).trans (term_open fit (inside hl lt) _ _)
theorem meets_test (shut : Shut C Cs v g T.ν) (sum : ∀ n < v.stock, y₀ (nameOf 0 n) = ∑ a, beyond (u a) n) {picks : List Pick} {i : ℕ} {π : Pick}
    (iv : (world H g C C' Cs cap key I v T y₀).Inv s) (rd : Ready key Cs l B₀) (ph : Phase key I Cs l e picks i B₀ s.book)
    (le : picks.length ≤ l.positions.length) (hπ : picks[i]? = some π) :
    All (host H g C C' Cs cap key) ((T.hands C Cs v).test l i π (number key I l i π, openedAt g key I l i π)) s fun z t =>
      (world H g C C' Cs cap key I v T y₀).Inv t ∧ t.1.2.shifts = s.1.2.shifts ∧
      if I.Passes key (l.at i) π.chal then z = some (modq (y₀ (l.at i).attempt).1 + modq (scale π.chal key.2.1)) ∧ Ended Cs l i picks.length B₀ t.book
      else z = none ∧ Phase key I Cs l e picks (i + 1) B₀ t.book := by
  have li : i < picks.length := (List.getElem?_eq_some_iff.1 hπ).1
  have lt : i < l.positions.length := li.trans_le le
  have hx := inside hl lt
  obtain ⟨n, hn, n', hn', e₁, e₂⟩ := id hx
  set d := number key I l i π with hd
  set x := openedAt g key I l i π with hxo
  have told' (B : Book p) (j a r) (hB : B.lists j l.coin = some (openAt key I l e picks picks.length a r)) (f : Listing p → Pick → Fp → Label R) :
      (do let o ← B.lists j l.coin; pure (j, f o.list (← o.picks[i]?) (← o.told i)) : Option _) = some (j, f l π d) := by
    simp [hB, openAt, (List.getElem?_eq_some_iff.1 hπ).2, li, hd]
  refine (round_answer (π := π) (book := State.book) (G := Sent g C Cs s (.answer l i π d x)) lt (fun dn j rest out t _ k fr ls => ?_) ⟨rfl, rfl, rfl⟩ ph).bind
    fun out t k => ?_
  · refine (all_answer (fr.key.trans rd.key) (act_answer ls hπ li)).mono fun r w c => ?_
    have m : r = some ⟨.answer l i π d x, sendAt g C Cs j (.answer l i π d x)⟩ := by
      rw [c.1, messageAt]
      exact congrArg (Option.map _) ((if_pos trivial).trans (told' (answered key I l e picks π picks.length i t.book j) j (i + 1) i
        (by simp [answered, Book.calls, Book.put]) (.answer · i · · x)))
    rw [m, c.2]; exact ⟨k.put _, .refl _⟩
  obtain ⟨⟨a, b, rfl⟩, at'⟩ := k
  obtain ⟨str, hstr⟩ : ∃ str : p.Place → Parts R, str = honest C (.attempt (l.at i).attempt) fun a => streamsAt g Cs a v.signers (l.at i).attempt := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : GuardP R × Guard2 R, G = g (.guards (l.at i).kit) := ⟨_, rfl⟩
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : R.K, b₀ = bitAt I (l.at i).kit d := ⟨_, rfl⟩
  have tot : T.total C v (.answer l i π d x) ((l.signers \ Cs).toList.map fun j => some ⟨.answer l i π d x, sendAt g C Cs j (.answer l i π d x)⟩) = fun t =>
      ((str t).2.2.1, fun b => (str t).2.2.2 b + G.2.2 t b * ((g .locks).2 * (1 + b₀) + if b then 0 else (g .locks).2) + ∑ t', (str t').2.1 t b) := by
    rw [hstr, hG, hb₀]; exact (h.total fit fine (l := .answer l i π d x) hl.1 hx).trans (term_answer fit hx _ _ d)
  have tot' : T.total C v (.respond l i π d) ((l.signers \ Cs).toList.map fun j => some ⟨.respond l i π d, sendAt g C Cs j (.respond l i π d)⟩) =
      modq (scale π.chal key.2.1) + ∑ t, (str t).1 := by
    rw [hstr]; exact (h.total fit fine (l := .respond l i π d) hl.1 hx).trans (term_respond _ _ d)
  dsimp only
  rw [tot]
  dsimp only
  set A := p.keeper (.attempt (l.at i).attempt) with hA
  let κ (t) := tokenAt g Cs T.ν (A t) v.signers (l.at i).attempt
  have tok (t) (c : A t ∉ C) : (str t).2.2.1 + (if A t ∈ C then 0 else T.ν.token (l.at i).attempt (A t)).1 = (κ t).1 := by
    simp only [hstr, honest, ← hA, if_neg c]; rfl
  refine (each_oracle (out := fun t => (str t).2.1) fun t' => ?_).bind fun w t₁ k => ?_
  · by_cases c : A t' ∈ C
    · rw [if_pos c]; exact .pure ⟨by simp only [hstr, honest, ← hA, if_pos c]; rfl, rfl⟩
    · rw [if_neg c]
      refine ((all_oracle _).mono fun r w k => ⟨?_, k.2⟩).map
      rw [k.1, tok t' c]
      simp only [hstr, honest, ← hA, if_neg c]
      have := h.wrap fit hn (t := t') (by rw [← e₁]; exact c)
      rw [← e₁] at this; exact this
  obtain ⟨rfl, rfl⟩ := k
  have key' (b : Bool) (t') : (str t').2.2.2 b + G.2.2 t' b * ((g .locks).2 * (1 + b₀) + if b then 0 else (g .locks).2) + ∑ t'', (str t'').2.1 t' b -
      ∑ t'', (str t'').2.1 t' b + (if A t' ∈ C then 0 else T.ν.token (l.at i).attempt (A t')).2 b =
        (if A t' ∈ C then 0 else (κ t').2 b) + G.2.2 t' b * ((g .locks).2 * (1 + b₀) + if b then 0 else (g .locks).2) := by
    simp only [hstr, honest, ← hA, κ, tokenAt]
    split_ifs <;> simp <;> ring
  have cm (b : Bool) (t') : T.sealed.1 (l.at i).attempt.unpair.2 t' b = g (.oracle (.show (l.at i).attempt (A t') b (if A t' ∈ C then 0 else (κ t').2 b))) := by
    have := h.show fit hn t' b
    rw [← e₁] at this
    rw [← this, e₁, Nat.unpair_pair]
  have kept (w : State R) (fr : Frame B₀ w.book) (j) (hj : j ∈ l.signers \ Cs) : w.book.kept j (l.at i).attempt.unpair.1 = T.sealed := by
    rw [e₁, Nat.unpair_pair, fr.kept, ← ph.1.kept]; exact iv.2.2 j (hl.1 ▸ hj)
  have two : (g .locks).2 + (g .locks).2 = 0 := CharTwo.add_self_eq_zero _
  have sh (b : Bool) (t') {x} (e' : x = if A t' ∈ C then 0 else (κ t').2 b) :
      (g (.oracle (.show (l.at i).attempt (A t') b x)) : Word) = T.sealed.1 (l.at i).attempt.unpair.2 t' b := by rw [e', cm]
  refine (each_oracle fun t' => by exact all_oracle _).bind fun c t₁ k => ?_
  obtain ⟨rfl, rfl⟩ := k
  by_cases pa : I.Passes key (l.at i) π.chal
  · have one : b₀ = 1 := hb₀.trans (if_pos pa)
    have kt (t') := (key' true t').trans (show _ = if A t' ∈ C then 0 else (κ t').2 true by rw [one, mul_add (g .locks).2, mul_one, two]; simp)
    simp only [if_pos pa]
    rw [if_pos (funext fun t' => sh true t' (kt t'))]
    refine (round_respond (book := State.book) (G := Sent g C Cs t₁ (.respond l i π d)) (fun dn j rest out w _ k fr ls => ?_) ⟨rfl, rfl, rfl⟩ at').bind fun out w k => ?_
    · refine All.map (all_call (fr.key.trans rd.key) (by trivial) fun z hz => ?_)
      rw [act_respond ls] at hz
      rw [mem_lawWith_pure.1 hz]
      have m : messageAt g C Cs w.book 0 (.respond j l.coin i) True = some ⟨.respond l i π d, sendAt g C Cs j (.respond l i π d)⟩ := by
        rw [messageAt]
        exact congrArg (Option.map _) ((if_pos trivial).trans (told' _ j (i + 1) i ls (.respond · i)))
      exact ⟨m ▸ k.put _, .refl _⟩
    obtain ⟨⟨a', b', rfl⟩, at''⟩ := k
    rw [tot']
    refine (each_oracle (out := honest C (.attempt (l.at i).attempt) fun a => let κ := tokenAt g Cs T.ν a v.signers (l.at i).attempt
      (g (.oracle (.cover (l.at i).attempt a κ.1 (κ.2 true))) : Vec 5 Fq)) fun t' => ?_).bind fun V w' k => ?_
    · by_cases c : A t' ∈ C
      · rw [if_pos c]; exact .pure ⟨by simp only [honest, ← hA, if_pos c], rfl⟩
      · rw [if_neg c]
        refine (all_oracle _).mono fun r w k => ⟨?_, k.2⟩
        rw [k.1, tok t' c, kt t', if_neg c]; simp only [honest, ← hA, if_neg c]; rfl
    obtain ⟨rfl, rfl⟩ := k
    refine (round_free (book := State.book) (G := Still' w') rd.form.2.2 (fun dn j rest out z sp k fr ls => ?_) ⟨rfl, rfl⟩ at'').bind fun _ z k => .pure
      ⟨inv_of iv (k.1.1.trans (a'.trans a)) (k.1.2.trans (b'.trans b)) ph.1 k.2.1, by rw [k.1.1, a', a], congrArg some ?_, k.2⟩
    · refine (all_show (fr.key.trans rd.key) ls (funext fun t' => ?_) fun _ c => act_show ls c true).mono fun _ _ c => c ▸ ⟨k, .refl _⟩
      exact (sh true t' (kt t')).trans (by rw [← kept z fr j (split_list sp).1]; rfl)
    · have := h.covered fit fine.ok hn
      rw [← e₁] at this
      rw [e₁, sum n hn, ← this, ← e₁]
      simp only [hstr]; abel
  · have zero : b₀ = 0 := hb₀.trans (if_neg pa)
    have kf (t') := (key' false t').trans (show _ = if A t' ∈ C then 0 else (κ t').2 false by rw [zero, add_zero, mul_one]; simp [two])
    simp only [if_neg pa]
    rw [if_neg fun c => ?_]
    · refine (round_refuse (book := State.book) (G := Still' t₁) (fun dn j rest out z sp k fr ls => ?_) ⟨rfl, rfl⟩ at').bind fun _ z k => .pure
        ⟨inv_of iv (k.1.1.trans a) (k.1.2.trans b) ph.1 k.2.1, by rw [k.1.1, a], rfl, k.2⟩
      refine (all_show (fr.key.trans rd.key) ls (funext fun t' => ?_) fun _ c => act_show ls c false).mono fun _ _ c => c ▸ ⟨k, .refl _⟩
      exact (sh false t' (kf t')).trans (by rw [← kept z fr j (split_list sp).1]; rfl)
    · obtain ⟨t', c', ne⟩ := shut n hn n' hn'
      rw [← e₁, ← e₂] at ne
      rw [← e₁] at c'
      have := (congrFun c t').trans (cm true t')
      rw [key' true t', if_neg (show A t' ∉ C from c'), zero, add_zero, mul_one, if_pos rfl, add_zero, hG] at this
      exact ne this
omit hl in
theorem meets (shut : Shut C Cs v g T.ν) (sum : ∀ n < v.stock, y₀ (nameOf 0 n) = ∑ a, beyond (u a) n) :
    Meets (world H g C C' Cs cap key I v T y₀) (T.hands C Cs v) H key I (fun n => modq (y₀ n).1) Cs v T.sealed where
  hash x s := All.call (x := Sum.inl x) fun r hr => by rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact ⟨rfl, rfl⟩
  plus e l i s iv hk := by
    refine All.map (all_call hk (by trivial) fun z hz => ?_)
    obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hz
    rw [law_vault] at hy
    obtain ⟨a, b⟩ := (plus_mem (key := key)).1 hy
    exact ⟨⟨by rw [← iv.1]; exact congrArg (·.items) b, iv.2⟩, rfl, congrArg (·.shifts) b, a, fun _ _ _ _ x => x⟩
  list l s hl iv rd := (meets_list h fit fine hl iv rd).mono fun _ _ k => ⟨k.1, k.2.1, k.2.2.1, k.2.2.2, by simp [world]⟩
  ahead l e held i B₀ s y π hl iv rd ph al hi lt hy hπ := by
    have len : held.length = (held.map (·.1)).length := by simp
    rw [len] at hi lt hy hπ ⊢
    refine (meets_ahead h fit fine hl iv rd ph hi lt hy hπ).mono fun x t k => ⟨k.1, k.2.1, k.2.2.1, fun n π' x' hn => ?_⟩
    rcases lt_or_ge n held.length with c | c
    · exact al n π' x' (by rwa [List.getElem?_append_left c] at hn)
    · rw [List.getElem?_append_right c] at hn
      obtain ⟨z, e'⟩ := List.getElem?_eq_some_iff.1 hn
      obtain rfl : n = held.length := by simp at z; omega
      simp only [Nat.sub_self, List.getElem_cons_zero, Prod.mk.injEq] at e'
      rw [← e'.1, ← e'.2, k.2.2.2, ← len]
  test l e held i B₀ s π x hl iv rd ph al le hx := by
    have len : held.length = (held.map (·.1)).length := by simp
    rw [al i π x hx, len]
    refine (meets_test h fit fine hl shut sum iv rd ph (len ▸ le) (by simp [hx])).mono fun z t k => ⟨k.1, k.2.1, ?_⟩
    have := k.2.2
    split_ifs at this ⊢
    exacts [this, ⟨this.1, this.2, al⟩]

end OutsideTables.Wire.Calm
