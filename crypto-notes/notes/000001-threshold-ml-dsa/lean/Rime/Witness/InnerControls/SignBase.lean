import Rime.Witness.Live.SignDealt
import Rime.Witness.Live.SignFlip
import Rime.Witness.Live.SignSession
noncomputable section
namespace Rime.Live.Sign
open Classical Function Common Finset Rime.Ctl
open Shared.Games Shared.GamesRime
variable {G : Setting} {T : Signer G} {st : Ctl.Step T} {ρ : Room} {v : Handler T} {g : Group G} {a : Party G → Share G}
theorem Runs.step {L L' l x r k n s} (i) (e : L i = s) (h : (r, k, n) ∈ (fixed v (st g (a i) ρ x s)).support) (hn : n.length ≤ 2)
    (t : Runs st ρ v g a (update L i k) l L') : Runs st ρ v g a L (⟨i, x, r, n⟩ :: l) L' := .cons (e ▸ h) hn t
theorem Runs.next {L L' L'' l l'} (_ : Runs st ρ v g a L l L') (h : Runs st ρ v g a L' l' L'') : Runs st ρ v g a L' l' L'' := h
def play (vs : Party G → Option G.W.identity.VK) (l : List (Move T)) : Calls T := setup vs ++ l.map Move.dealt
theorem play_at {vs} {l : List (Move T)} (k : ℕ) {m} (e : l[k]? = some m) : m.dealt ∈ play vs l :=
  List.mem_append_right _ (List.mem_map_of_mem (List.mem_of_getElem? e))
theorem Runs.at {st' L L₁ L₂ L₃ L₄ L₅ l l₁ l₂} (_ : Runs st ρ v g a L l L₁) (_ : Runs st' ρ v g a L₂ l₁ L₃) (_ : Runs st' ρ v g a L₄ l₂ L₅)
    (vs) (k : ℕ) {m} (e : (l ++ l₁ ++ l₂)[k]? = some m) : m.dealt ∈ play vs (l ++ l₁ ++ l₂) := play_at k e
theorem move_of {vs} {l : List (Move T)} {i k f x r} (h : ⟨.request i k f x, r⟩ ∈ play vs l) :
    (⟨i, x, r.1, r.2⟩ : Move T) ∈ l ∧ k = (0, 0) := by
  rcases List.mem_append.1 h with h | h
  · simp [setup, loads] at h
  · obtain ⟨m, hm, e⟩ := List.mem_map.1 h
    cases e; exact ⟨hm, rfl⟩
theorem alone {vs} {l : List (Move T)} (i) (h : ∀ m ∈ l, m.i = i) : Alone (play vs l) :=
  ⟨i, (0, 0), fun _ _ _ _ _ m => ⟨h _ (move_of m).1, (move_of m).2⟩⟩
theorem logOf_append (a b : List (Move T)) : logOf (a ++ b) = logOf b ++ logOf a := by
  induction a with
  | nil => simp [logOf]
  | cons x a ih => simp [logOf, ih]
def Move.no (m : Move T) : Move T := ⟨m.i, m.x, none, []⟩
inductive Stops (ρ : Room) (v : Handler T) (g : Group G) (a : Party G → Share G) : (Party G → T.Link) → List (Move T) → Prop
  | nil (L) : Stops ρ v g a L []
  | cons {L l k s} {m : Move T} : L m.i = s → (∀ o ∈ (fixed v (T.step g (a m.i) ρ m.x s)).support, o = (none, k, [])) →
      Stops ρ v g a (update L m.i k) l → Stops ρ v g a L (m :: l)
theorem Stops.dealt (C' : PieceSet G) {tb : Ctl.Table T} {L l} (h : Stops ρ v g a L l) (s : Dealt.State T) (hs : Ready tb v g a s)
    (hi : ∀ m ∈ l, Honest m.i) (hL : ∀ i, s.links (i, 0, 0) = L i) (hr : room (s.log.map (g.gid, ·)) g.gid = ρ) {l₃ s₃}
    (go : Goes tb (Dealt.answer C') s l₃ s₃) (e : l₃.map (·.1) = (l.map Move.dealt).map (·.1)) :
    l₃ = (l.map Move.no).map Move.dealt ∧ s₃.log = s.log := by
  induction h generalizing s l₃ with
  | nil L => obtain rfl := List.map_eq_nil_iff.1 e; cases go; exact ⟨rfl, rfl⟩
  | @cons L l k s₀ m e₀ h₁ _ ih =>
    cases go with
    | nil => cases e
    | @cons _ s' _ x r l' g₁ g₂ =>
      obtain rfl : x = .request m.i (0, 0) true m.x := (List.cons.inj e).1
      rw [← hosts G T C', hs.request T.step C' (hi m List.mem_cons_self), hr, hL, e₀] at g₁
      obtain ⟨o, ho, q⟩ := (PMF.mem_support_map_iff _ _ _).1 g₁
      obtain rfl := h₁ o ho
      cases q
      obtain ⟨e₁, e₂⟩ := ih { s with links := update s.links (m.i, 0, 0) k } ⟨hs.1, hs.2, hs.3⟩
        (fun y hy => hi y (List.mem_cons_of_mem _ hy)) (fun j => by by_cases e : j = m.i <;> simp [e, hL]) hr g₂ (List.cons.inj e).2
      exact ⟨congrArg _ e₁, e₂⟩
theorem Goes.one {Q Z σ : Type} {R : Q → Type} {V : Z → Type} {tb : (z : Z) → V z} {h : (x : Q) → σ → Prog Z V (R x × σ)}
    {s x r s₁ k t o} (p : fixed tb (h x s) = .pure o) (a : Goes tb h s [⟨x, r⟩] s₁) (b : Goes tb h s k t)
    (e : k.map (·.1) = [x]) : k = [⟨x, r⟩] ∧ t = s₁ := by
  cases b with
  | nil => cases e
  | cons b₁ b₂ =>
    obtain ⟨rfl, e'⟩ := List.cons.inj e
    obtain rfl := List.map_eq_nil_iff.1 e'
    cases b₂
    cases a with
    | cons a₁ a₂ =>
      cases a₂
      rw [p, PMF.mem_support_pure_iff] at a₁ b₁
      cases b₁.trans a₁.symm; exact ⟨rfl, rfl⟩
theorem control_of (C' : PieceSet G) {lead : Lead} {Break} (hC : G.W.C ⊆ C'.1) (z : Zero G) (hp : ∀ j u, v (.pair j u) = G.W.prf.use 0 u)
    (hs : ∀ x, v (.h x) ∈ (T.law x).support) (vs) {l l₁ l₁' l₂ L L₁ L₁' L₂}
    (h : Runs T.step ρ v (group vs) share (fun _ => T.empty) l L) (h₁ : Runs T.step ρ v (group vs) share L l₁ L₁)
    (h₁' : Runs st ρ v (group vs) share L l₁' L₁') (h₂ : Runs st ρ v (group vs) share L₁' l₂ L₂)
    (ld : lead.Holds (l₁.map Move.dealt) (l₁'.map Move.dealt)) (ne : l₂ ≠ []) (sent : ∀ m ∈ l₁ ++ l₁' ++ l₂, m.r.isSome)
    (hi : ∀ x ∈ l ++ l₁ ++ l₁' ++ l₂, Honest x.i) (r₀ : ∀ n, n <+: l ++ l₁ → room ((logOf n).map (0, ·)) 0 = ρ)
    (r : ∀ n, n <+: l ++ l₁' ++ l₂ → n ≠ l ++ l₁' ++ l₂ → room ((logOf n).map (0, ·)) 0 = ρ)
    (no : Stops ρ v (group vs) share L₁ l₂) (b : Break (tableOf v) (play vs (l ++ l₁' ++ l₂)) (logOf (l ++ l₁' ++ l₂)))
    (nb : ¬ Break (tableOf v) (play vs (l ++ l₁ ++ l₂.map Move.no)) (logOf (l ++ l₁)))
    (sure : lead = .calls → ∃ m, l₁ = [m] ∧ NoDraw (T.step (group vs) (share m.i) ρ m.x (L m.i)) := by exact fun e => nomatch e) :
    Control T st lead Break := by
  have R := ready_ready (tableOf v) (tableOf_serves hp) vs
  have e₀ : (ready T vs).log = [] := rfl
  have e₁ : (group vs).gid = 0 := rfl
  obtain ⟨K, k, g⟩ := h.dealt C' (ready T vs) R (fun x hx => hi x (by simp [hx])) (fun _ => rfl)
    fun n p _ => by simpa only [e₀, e₁, List.append_nil] using r₀ n (p.trans (List.prefix_append _ _))
  obtain ⟨K₁, k₁, g₁⟩ := h₁.dealt C' { ready T vs with links := K, log := logOf l ++ (ready T vs).log } ⟨R.1, R.2, R.3⟩
    (fun x hx => hi x (by simp [hx])) k fun n p _ => by
      simpa only [e₀, e₁, List.append_nil, logOf_append] using r₀ (l ++ n) ((List.prefix_append_right_inj _).2 p)
  obtain ⟨K₁', k₁', g₁'⟩ := h₁'.dealt C' { ready T vs with links := K, log := logOf l ++ (ready T vs).log } ⟨R.1, R.2, R.3⟩
    (fun x hx => hi x (by simp [hx])) k fun n p q => by
      simpa only [e₀, e₁, List.append_nil, logOf_append] using r (l ++ n)
        (((List.prefix_append_right_inj _).2 p).trans (List.prefix_append _ _)) fun e => by
          have := p.length_le; have := congrArg List.length e; have := List.length_pos_iff.2 ne
          simp only [List.length_append] at *; omega
  obtain ⟨K₂, -, g₂⟩ := h₂.dealt C' { ready T vs with links := K₁', log := logOf l₁' ++ (logOf l ++ (ready T vs).log) } ⟨R.1, R.2, R.3⟩
    (fun x hx => hi x (by simp [hx])) k₁' fun n p q => by
      simpa only [e₀, e₁, List.append_nil, logOf_append, List.append_assoc] using r (l ++ l₁' ++ n)
        ((List.prefix_append_right_inj _).2 p) (by simpa using q)
  have G₀ := (goes_setup T.step C' (tableOf v) z vs).append g
  rw [hosts G T C'] at G₀ g₁
  refine ⟨C', hC, tableOf v, tableOf_support hs, _, first_mem .weak C' _, _, _, _, _, _, _, _, _, G₀, g₁, g₁', ld, fun c k' t' g' e' => ?_, g₂,
    by simpa using ne, fun x hx => ?_, ?_, fun l₃ s₃ g₃ e => ?_⟩
  · obtain ⟨m, rfl, nd⟩ := sure c
    have q := Ready.request (s := { ready T vs with links := K, log := logOf l ++ (ready T vs).log }) ⟨R.1, R.2, R.3⟩ T.step C'
      (hi m (by simp)) m.x
    have ro : room ((logOf l ++ (ready T vs).log).map ((group vs).gid, ·)) (group vs).gid = ρ := by
      simpa only [e₀, e₁, List.append_nil] using r₀ l (List.prefix_append _ _)
    simp only [ro, k, fixed_of_noDraw _ nd, PMF.pure_map, hosts G T C'] at q
    exact Goes.one q g₁ g' e'
  · rw [← List.map_append, ← List.map_append] at hx
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx; exact sent m hm
  · simpa only [play, e₀, List.append_nil, logOf_append, List.append_assoc, List.map_append] using b
  · obtain ⟨rfl, e'⟩ := no.dealt C' { ready T vs with links := K₁, log := logOf l₁ ++ (logOf l ++ (ready T vs).log) } ⟨R.1, R.2, R.3⟩
      (fun x hx => hi x (by simp [hx])) k₁ (by simpa only [e₀, e₁, List.append_nil, logOf_append] using r₀ _ (List.prefix_refl _)) g₃ e
    refine ⟨fun x hx => ?_, ?_⟩
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx; obtain ⟨m, -, rfl⟩ := List.mem_map.1 hm; rfl
    · rw [e']; simpa only [play, e₀, List.append_nil, logOf_append, List.append_assoc, List.map_append] using nb
theorem control_free (w : Wide G) (C' : PieceSet G) {lead : Lead} {Break} (hC : G.W.C ⊆ C'.1) (z : Zero G)
    (hp : ∀ j u, v (.pair j u) = G.W.prf.use 0 u) (hs : ∀ x, v (.h x) ∈ (T.law x).support) (vs) {l l₁ l₁' l₂ L L₁ L₁' L₂}
    (h : Runs T.step free v (group vs) share (fun _ => T.empty) l L) (h₁ : Runs T.step free v (group vs) share L l₁ L₁)
    (h₁' : Runs st free v (group vs) share L l₁' L₁') (h₂ : Runs st free v (group vs) share L₁' l₂ L₂)
    (ld : lead.Holds (l₁.map Move.dealt) (l₁'.map Move.dealt)) (ne : l₂ ≠ []) (sent : ∀ m ∈ l₁ ++ l₁' ++ l₂, m.r.isSome)
    (hi : ∀ x ∈ l ++ l₁ ++ l₁' ++ l₂, Honest x.i) (n : (l ++ l₁ ++ l₁' ++ l₂).length < 20)
    (no : Stops free v (group vs) share L₁ l₂) (b : Break (tableOf v) (play vs (l ++ l₁' ++ l₂)) (logOf (l ++ l₁' ++ l₂)))
    (nb : ¬ Break (tableOf v) (play vs (l ++ l₁ ++ l₂.map Move.no)) (logOf (l ++ l₁)))
    (sure : lead = .calls → ∃ m, l₁ = [m] ∧ NoDraw (T.step (group vs) (share m.i) free m.x (L m.i)) := by exact fun e => nomatch e) :
    Control T st lead Break := by
  simp only [List.length_append] at n
  refine control_of C' hC z hp hs vs h h₁ h₁' h₂ ld ne sent hi
    (fun x p => w.room _ _ (by have := (h.append h₁).short x p; rw [List.length_append] at this; omega)) (fun x p _ => w.room _ _ ?_) no b nb sure
  have a := h.short l (List.prefix_refl _)
  rw [List.append_assoc] at p
  rcases List.prefix_or_prefix_of_prefix p (List.prefix_append _ _) with q | ⟨y, rfl⟩
  · have := h.short x q; omega
  · have := (h₁'.append h₂).short y ((List.prefix_append_right_inj _).1 p)
    rw [logOf_append, List.length_append]; rw [List.length_append] at this; omega
theorem challenge_eq (hv : ∀ y, v (.f y) = hash y) (b w) : Ctl.challenge (tableOf v) (List.replicate 64 b ++ w1Encode w) = chal b := by
  simp only [Ctl.challenge, tableOf, hv, hash_point, take_const 48 (by decide)]; rfl
def shut : Room := ⟨true, true, fun _ => false⟩
theorem room_shut (h₁ : G.W.qOff = 99) (h₂ : G.W.qC = 99) (h₃ : G.W.qS = 0) (log : List (Party G × Note G)) (n : log.length < 99)
    (h : sessionIds log = ∅) : room (log.map (0, ·)) 0 = shut := by
  have u : under (log.map ((0 : Dig), ·)) 0 = log := by simp [under, List.filter_map, comp_def]
  simp only [room, shut, Room.mk.injEq, decide_eq_true_eq, u, h, h₁, h₂, h₃]
  exact ⟨List.countP_le_length.trans_lt (by simpa using n), List.countP_le_length.trans_lt n, funext fun _ => by simp⟩
theorem take_ne : B.take 64 (1 : Seed) ≠ B.take 64 (0 : Seed) := fun e => absurd (congrFun e 0) (by decide)
end Rime.Live.Sign
