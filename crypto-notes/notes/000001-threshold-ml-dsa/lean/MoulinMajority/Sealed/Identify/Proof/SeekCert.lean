import MoulinMajority.Sealed.Identify.Proof.SeekPlan
import MoulinMajority.Sealed.Identify.Proof.SureGive
import MoulinMajority.Sealed.Identify.Proof.Count
import MoulinMajority.Sealed.Proof.CountsGains
import MoulinMajority.Proof.Packed.BoundWiden
/-! # The log of hashes names the node of each sum -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Seek
open Classical Finset Function Common Common.Threshold
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Sure (Code)
variable {G : Setup} {V α β γ : Type} {D : Form G V} (strict : Prop)

/-- A start that is answered with a nonce has a task that passes the tests. -/
def Plaus : (x : Threshold.Move (layered D)) → x.Reply → Prop
  | .step _ _ (.inr (.start _ t _)), r => (∃ u, r.elim .nothing (·.1.1) = Word.nonce u) → t.Ok
  | _, _ => True
/-- Q holds at each end, with the log of hashes. If strict holds, answers to starts are those of the game. -/
def Cert : Code D α → Traces G → (α → Traces G → Prop) → Prop
  | .ret a, L, Q => Q a L
  | .draw _ k, L, Q => ∀ b, Cert (k b) L Q
  | .ask (.inl x) k, L, Q => ∀ r, (strict → Plaus x r) → Cert (k r) (hashed x r ++ L) Q
  | .ask (.inr _) k, L, Q => ∀ a, Cert (k a) L Q
def Good (m : Held G) (L : Traces G) : Prop := strict → ∀ e ∈ sums m.read, Fair L (sums m.read) e
structure Does (L₀ : Traces G) (p : Coordinator D α) (k : ℕ) (Q : α → Traces G → Prop) : Prop where
  out : ∀ m L, L₀ ⊆ L → Good strict m L → Cert strict (p m) L fun r L' => L ⊆ L' ∧ L'.length ≤ L.length + k ∧ Good strict r.2 L' ∧ Q r.1 L'
structure Quiet (p : Coordinator D α) : Prop where out : ∀ L₀, Does strict L₀ p 0 fun _ _ => True
variable {strict} {L L' L₀ : Traces G} {k n : ℕ}
theorem Cert.bind {p : Code D α} {f : α → Code D β} {Q : α → Traces G → Prop} {T : β → Traces G → Prop} (h : Cert strict p L Q)
    (h' : ∀ a L', Q a L' → Cert strict (f a) L' T) : Cert strict (p.bind f) L T := by
  induction p generalizing L with
  | ret a => exact h' a L h
  | draw q g ih => exact fun b => ih b (h b)
  | ask x g ih => rcases x with x | x; exacts [fun r u => ih r (h r u), fun a => ih a (h a)]
theorem Cert.mono {p : Code D α} {Q Q' : α → Traces G → Prop} (h : Cert strict p L Q) (u : ∀ a L', Q a L' → Q' a L') : Cert strict p L Q' := by
  induction p generalizing L with
  | ret a => exact u a L h
  | draw q g ih => exact fun b => ih b (h b)
  | ask x g ih => rcases x with x | x; exacts [fun r v => ih r (h r v), fun a => ih a (h a)]
theorem heard_sub (h : L ⊆ L') : heard L ⊆ heard L' := List.map_subset _ h
theorem Named.mono {l v s} (h : Named (heard L) l v s) (u : L ⊆ L') : Named (heard L') l v s :=
  h.imp (fun ⟨e, t, n, r, f, p, c, e'⟩ => ⟨e, t, n, r, f, p, c.mono (heard_sub u), e'⟩) fun ⟨e, t, n, c, e'⟩ => ⟨e, t, n, heard_sub u c, e'⟩
theorem Fair.mono {E E' : List (Entry G)} {e} (h : Fair L E e) (u : L ⊆ L') (v : E ⊆ E') : Fair L' E' e :=
  ⟨h.1, h.2.1, h.2.2.1.mono u, h.2.2.2.1, fun j m => let ⟨y, w⟩ := h.2.2.2.2 j m; ⟨y, v w⟩⟩
theorem Good.mono {m : Held G} (h : Good strict m L) (u : L ⊆ L') : Good strict m L' := fun s e me => (h s e me).mono u (List.Subset.refl _)
variable {Q Q' : α → Traces G → Prop} {T : β → Traces G → Prop}
theorem Does.bind {p : Coordinator D α} {f : α → Coordinator D β} (h : Does strict L₀ p k Q) (h' : ∀ a L₁, L₀ ⊆ L₁ → Q a L₁ → Does strict L₁ (f a) n T) :
    Does strict L₀ (p >>= f) (k + n) T :=
  ⟨fun m L u g => Cert.bind (p := p m) (h.out m L u g) fun r L' ⟨a, b, c, d⟩ => ((h' r.1 L' (List.Subset.trans u a) d).out r.2 L' (List.Subset.refl _) c).mono
    fun _ _ ⟨a', b', c', d'⟩ => ⟨List.Subset.trans a a', by omega, c', d'⟩⟩
theorem Does.mono {p : Coordinator D α} (h : Does strict L₀ p k Q) (l : k ≤ n) (u : ∀ a L, L₀ ⊆ L → Q a L → Q' a L) : Does strict L₀ p n Q' :=
  ⟨fun m L v g => (h.out m L v g).mono fun _ _ ⟨a, b, c, d⟩ => ⟨a, by omega, c, u _ _ (List.Subset.trans v a) d⟩⟩
theorem Does.from {p : Coordinator D α} (h : Does strict L₀ p k Q) (u : L₀ ⊆ L) : Does strict L p k Q := ⟨fun m L' v => h.out m L' (List.Subset.trans u v)⟩
theorem Does.ret {a : α} (h : ∀ L, L₀ ⊆ L → Q a L) : Does strict L₀ (pure a : Coordinator D α) k Q :=
  ⟨fun _ L u g => ⟨List.Subset.refl _, Nat.le_add_right .., g, h L u⟩⟩
theorem Does.done (a : α) : Does strict L₀ (pure a : Coordinator D α) k fun _ _ => True := .ret fun _ _ => trivial
theorem Does.map {p : Coordinator D α} (f : α → β) (h : Does strict L₀ p k fun a => T (f a)) : Does strict L₀ (f <$> p) k T :=
  ⟨fun m L u g => Cert.bind (p := p m) (h.out m L u g) fun _ _ v => v⟩
theorem Does.ite {u : Prop} {_ : Decidable u} {p q : Coordinator D α} (h : Does strict L₀ p k Q) (h' : Does strict L₀ q k Q) :
    Does strict L₀ (if u then p else q) k Q := by split_ifs; exacts [h, h']
theorem Does.then {p : Coordinator D α} {f : α → Coordinator D β} (h : Quiet strict p) (h' : ∀ a, Does strict L₀ (f a) n T) : Does strict L₀ (p >>= f) n T :=
  ((h.out L₀).bind fun a _ u _ => (h' a).from u).mono (by omega) fun _ _ _ => id
theorem Quiet.then {p : Coordinator D α} {f : α → Coordinator D β} (h : Quiet strict p) (h' : ∀ a, Quiet strict (f a)) : Quiet strict (p >>= f) :=
  ⟨fun L => .then h fun a => (h' a).out L⟩
theorem quiet_ret (a : α) : Quiet strict (pure a : Coordinator D α) := ⟨fun _ => .done a⟩
theorem Quiet.map {p : Coordinator D α} (f : α → β) (h : Quiet strict p) : Quiet strict (f <$> p) := ⟨fun L => .map f (h.out L)⟩
theorem Quiet.ite {u : Prop} {_ : Decidable u} {p q : Coordinator D α} (h : Quiet strict p) (h' : Quiet strict q) : Quiet strict (if u then p else q) :=
  ⟨fun L => .ite (h.out L) (h'.out L)⟩
theorem quiet_elim {o : Option γ} {p : Coordinator D α} {f : γ → Coordinator D α} (h : Quiet strict p) (h' : ∀ x, Quiet strict (f x)) : Quiet strict (o.elim p f) := by
  cases o; exacts [h, h' _]
theorem same {m : Held G} (g : Good strict m L) : L ⊆ L ∧ L.length ≤ L.length + 0 ∧ Good strict m L ∧ True := ⟨List.Subset.refl _, le_rfl, g, trivial⟩
theorem quiet_ask (v : Seen G V) : Quiet strict (askCorrupt (D := D) v) := ⟨fun _ => ⟨fun _ _ _ g _ => same g⟩⟩
theorem quiet_drawn (p : PMF α) : Quiet strict (drawn (D := D) p) := ⟨fun _ => ⟨fun _ _ _ g _ => same g⟩⟩
theorem quiet_point {x : Point G} (h : ∀ y, hashed (D := D) (.oracle (.inr x)) y = []) : Quiet strict (point (D := D) x) :=
  ⟨fun _ => ⟨fun m L _ g y _ => show Cert strict (.ret (y, m)) _ _ by rw [h]; exact same g⟩⟩
theorem quiet_expand (u rid salt j c) : Quiet strict (expand (D := D) u rid salt j c) := (quiet_point fun _ => rfl).map _
theorem quiet_oracles (p : X α) : Quiet strict (oracles (D := D) p) := ⟨fun _ => ⟨fun m L _ g => Cert.bind (p := p.via _) (Q := fun _ L' => L' = L) (by
  induction p with
  | ret a => rfl
  | draw q f ih => exact ih
  | ask z f ih => exact fun r _ => ih r) fun _ _ e => by subst e; exact same g⟩⟩
theorem quiet_modify {f : Held G → Held G} (h : ∀ m, (f m).read = m.read) : Quiet strict (modify f : Coordinator D _) :=
  ⟨fun _ => ⟨fun m _ _ g => same (m := f m) fun s => by rw [h]; exact g s⟩⟩
theorem does_hash {x : Hashed G} (h : ∀ y, hashed (D := D) (.oracle (.inr (.hash x))) y = [(x, y)]) :
    Does strict L₀ (point (D := D) (.hash x)) 1 fun y L => (x, y) ∈ L :=
  ⟨fun m L _ g y _ => show Cert strict (.ret (y, m)) _ _ by
    rw [h]; exact ⟨List.subset_cons_self .., le_rfl, g.mono (List.subset_cons_self ..), .head _⟩⟩
theorem does_each {c : ℕ} {f : Fin c → Coordinator D α} {P : Fin c → α → Prop} (h : ∀ j L, Does strict L (f j) 0 fun a _ => P j a) (L) :
    Does strict L (each c f) 0 fun y _ => ∀ j, P j (y j) := by
  induction c generalizing L with
  | zero => exact .ret fun _ _ j => j.elim0
  | succ c ih => exact (h 0 L).bind (n := 0 + 0) fun _ L₁ _ a => (ih (fun j => h j.succ) L₁).bind fun _ _ _ b => .ret fun _ _ => Fin.cases a b
theorem quiet_each {c : ℕ} {f : Fin c → Coordinator D α} (h : ∀ j, Quiet strict (f j)) : Quiet strict (each c f) :=
  ⟨fun L => (does_each (P := fun _ _ => True) (fun j => (h j).out) L).mono le_rfl fun _ _ _ _ => trivial⟩
theorem quiet_mapM {f : γ → Coordinator D α} (h : ∀ x, Quiet strict (f x)) (l : List γ) : Quiet strict (l.mapM f) := by
  induction l with
  | nil => exact quiet_ret _
  | cons x l ih => rw [List.mapM_cons]; exact (h x).then fun _ => ih.then fun _ => quiet_ret _
theorem quiet_filterMapM {f : γ → Coordinator D (Option α)} (h : ∀ x, Quiet strict (f x)) (l : List γ) : Quiet strict (l.filterMapM f) := by
  induction l with
  | nil => exact quiet_ret _
  | cons x l ih =>
    rw [List.filterMapM_cons]
    refine (h x).then fun y => ?_
    cases y
    exacts [ih, ih.then fun _ => quiet_ret _]
/-- The word is a nonce only on a task that passes the tests. -/
def Starts (x : Order G V) (y : Word G) : Prop := ∀ p t src u, x = .start p t src → y = .nonce u → t.Ok
theorem does_tell (j x) : Does strict L₀ (tell (D := D) j x) 0 fun y _ => strict → Starts x y :=
  .map _ ⟨fun _ _ _ g r u => ⟨List.Subset.refl _, le_rfl, g, fun s p t src v e e' => by subst e; exact u s ⟨v, e'⟩⟩⟩
theorem does_gather (s v opens x) : Does strict L₀ (gather (D := D) s v opens x) 0 fun y _ => strict → ∀ j ∉ G.corrupt, Starts (x j) (y j) := by
  refine .then (quiet_ask _) fun a => (does_each (P := fun j y => strict → Starts (x j) y) (fun j L => ?_) _).bind (n := 0) fun y _ _ u =>
    .then (quiet_ask _) fun b => .then (quiet_modify fun _ => rfl) fun _ => .ret fun _ _ w j c p t src n e e' => ?_
  · exact .ite (does_tell j _) (.ret fun _ _ _ _ _ _ _ _ => nofun)
  · rw [if_neg c] at e'; split_ifs at e'
    exact u j w p t src n e e'
theorem quiet_give (s opens c x) : Quiet strict (give (D := D) s opens c x) := ⟨fun _ => (does_gather ..).mono le_rfl fun _ _ _ _ => trivial⟩

/-! ## The code of the coordinator -/
variable (hG : G.Ok) {t : Task G}
/-- The task passes the tests, or it has no honest party. -/
def Sound (strict : Prop) (t : Task G) : Prop := strict → t.Ok ∨ ∀ j ∈ t.parties, j ∈ G.corrupt
def Wide (t : Task G) (s : Finset (Party G)) : Prop := s ⊆ t.parties ∧ (t.Ok → G.threshold t.committee ≤ #s)
theorem wide_parties : Wide t t.parties := ⟨Subset.refl _, fun ok => ok.2.2.1⟩
theorem wide_signers : Wide t t.signers := ⟨signers_in t, enough_signers⟩
theorem wide_taggers (d) : Wide t (taggers t d) := by unfold taggers; split_ifs; exacts [wide_signers, wide_parties]
include hG in
theorem other_honest (ok : t.Ok) {s} (w : Wide t s) {i} (hi : i ∈ s \ G.corrupt) : ∃ j ∈ s.erase i, j ∉ G.corrupt := by
  by_contra! u
  have := card_le_card (s := s.erase i) (t := G.members t.committee ∩ G.corrupt) fun j m => mem_inter.2 ⟨ok.1 (w.1 (mem_of_mem_erase m)), u j m⟩
  have h₁ := (hG.2 t.committee).2.1
  have h₂ : 3 ≤ G.threshold t.committee := ((hG.2 t.committee).2.2.resolve_left (ok.2.1.mono ok.1).ne_empty).1
  have h₃ := w.2 ok
  have h₄ := card_erase_add_one (mem_sdiff.1 hi).1
  unfold Setup.f at h₁
  omega
theorem mem_sums {s : Finset (Party G)} {l v} {f : Party G → Mark} {g : Party G → Party G → Mark} {e} :
    e ∈ sums ((honest s).flatMap fun i => .sum l v s i (f i) :: (others s i).map fun j => .tag l v j i (g j i)) ↔ ∃ i ∈ s \ G.corrupt, e = (l, v, s, i, f i) := by
  simp only [sums, List.mem_filterMap, List.mem_flatMap, honest, mem_sort, List.mem_cons, List.mem_map]
  refine ⟨?_, fun ⟨i, m, u⟩ => ⟨_, ⟨i, m, .inl rfl⟩, congrArg some u.symm⟩⟩
  rintro ⟨x, ⟨i, m, rfl | ⟨j, -, rfl⟩⟩, u⟩
  · exact ⟨i, m, (Option.some.inj u).symm⟩
  · cases u
include hG in
theorem does_unwrapped {l v s} (fit : Sound strict t) (w : Wide t s) (named : Named (heard L₀) l v s) (S last c x) :
    Does strict L₀ (unwrapped (D := D) l v s S last c x) 0 fun _ _ => True := by
  unfold unwrapped; dsimp only
  refine .ite (.done _) (Does.bind (k := 0) (n := 0) (Q := fun _ _ => True) ⟨fun m L u g => same fun z e me => ?_⟩ fun _ L _ _ => ?_)
  · have app (a b : List (Read G)) : sums (a ++ b) = sums a ++ sums b := List.filterMap_append
    dsimp only at me ⊢
    rw [app] at me ⊢
    rcases List.mem_append.1 me with me | me
    · obtain ⟨i, hi, rfl⟩ := mem_sums.1 me
      have ok := (fit z).resolve_right fun a => (mem_sdiff.1 hi).2 (a i (w.1 (mem_sdiff.1 hi).1))
      exact ⟨hi, (card_le_card w.1).trans (parties_le hG ok), named.mono u, other_honest hG ok w hi,
        fun j hj => ⟨_, List.mem_append_left _ (mem_sums.2 ⟨j, hj, rfl⟩)⟩⟩
    · exact (g z e me).mono (List.Subset.refl _) (List.subset_append_right ..)
  · exact ((quiet_each fun i => .ite ((quiet_point fun _ => rfl).map _) (quiet_ret _)).then fun _ =>
      (quiet_each fun i => .ite (quiet_filterMapM (fun _ => (quiet_point fun _ => rfl).map _) _) (quiet_ret _)).then fun _ =>
        .ite (quiet_ret _) (.ite (quiet_ret _) ((quiet_give ..).then fun _ => quiet_ret _))).out L
/-- The log holds the chain of the record. -/
def Rec (t : Task G) (h : Record G) (L : Traces G) : Prop := ∃ first p, Chain (heard L) t h.nonces h.rid first p h.th ∧ p.length + 1 = h.log.rounds.length
theorem Rec.mono {h} (u : Rec t h L) (v : L ⊆ L') : Rec t h L' := let ⟨f, p, c, e⟩ := u; ⟨f, p, c.mono (heard_sub v), e⟩
variable (dec : Reader G) {h : Record G}
include hG in
theorem does_opened {s} (fit : Sound strict t) (r : Rec t h L₀) (e : s = taggers t h.log.rounds.length) (last c w) :
    Does strict L₀ (h.opened (D := D) dec t s last c w) 0 fun _ _ => True := by
  obtain ⟨f, p, ch, len⟩ := r
  unfold Record.opened
  refine (does_unwrapped hG fit (e ▸ wide_taggers _) (.inl ⟨rfl, _, _, _, _, _, ch, len ▸ e⟩) ..).bind (n := 0) fun y L _ _ => ?_
  split
  swap; · exact .done _
  exact .ite (.done _) (((quiet_each fun j => (quiet_each fun k => quiet_elim (quiet_ret _) fun _ => (quiet_expand ..).map _).then fun _ => quiet_ret _).map _).out L)
theorem does_wrap (r : Rec t h L₀) (s m v) : Does strict L₀ (h.wrap (D := D) s m v) 1 fun y L => Rec t y.1 L ∧ y.1.log.rounds.length = h.log.rounds.length + 1 :=
  .then (quiet_each fun j => .ite (quiet_point fun _ => rfl) (quiet_ret _)) fun _ => (does_hash fun _ => rfl).bind (n := 0) fun _ _ u a => .ret fun _ w =>
    let ⟨f, p, c, e⟩ := r.mono (List.Subset.trans u w)
    ⟨⟨f, _, .next c (List.mem_map.2 ⟨_, w a, rfl⟩), by simp [← e]⟩, by simp⟩
include hG in
theorem does_disclose (fit : Sound strict t) (r : Rec t h L₀) (c) : Does strict L₀ (h.disclose (D := D) t c) 0 fun _ _ => True := by
  obtain ⟨f, p, ch, -⟩ := r
  unfold Record.disclose
  refine .then (quiet_give ..) fun _ => (does_unwrapped hG fit wide_parties (.inr ⟨rfl, _, _, ch.named, rfl⟩) ..).bind (n := 0) fun y L _ _ => ?_
  split
  swap; · exact .done _
  refine .ite (.done _) (.then (quiet_each fun i => ?_) fun _ => .ite (.done _) (.then (quiet_modify fun _ => rfl) fun _ => .then (quiet_each fun i => ?_) fun _ => .done _))
  · exact .ite ((quiet_mapM (fun _ => by exact quiet_point fun _ => rfl) _).then fun _ => (quiet_mapM (fun _ => by exact quiet_point fun _ => rfl) _).then fun _ => quiet_ret _) (quiet_ret _)
  · exact .ite ((quiet_each fun j => .ite ((quiet_point fun _ => rfl).then fun _ => (quiet_point fun _ => rfl).then fun _ => quiet_ret _) (quiet_ret _)).then fun _ =>
      (quiet_each fun k => .ite (quiet_expand ..) (quiet_ret _)).then fun _ => quiet_ret _) (quiet_ret _)
theorem quiet_unbound (audited m) : Quiet strict (h.unbound (D := D) t audited m) :=
  (quiet_each fun i => .ite (quiet_each fun k => .ite (quiet_elim (quiet_ret _) fun _ => (quiet_point fun _ => rfl).map _) (quiet_ret _)) (quiet_ret _)).then fun _ => quiet_ret _
/-- The same chain and rounds. -/
def Alike (h h' : Record G) : Prop := h'.nonces = h.nonces ∧ h'.rid = h.rid ∧ h'.th = h.th ∧ h'.log = h.log
theorem Alike.rec' {h'} (u : Alike h h') (r : Rec t h L) : Rec t h' L := by
  obtain ⟨a, b, c, d⟩ := u; unfold Rec; rw [a, b, c, d]; exact r
theorem does_salted (x : Shot G) : Does strict L₀ (salted (D := D) x) 0 fun y _ => Alike x.h y :=
  .then ⟨fun _ => ⟨fun _ _ _ g => same g⟩⟩ fun _ => .then (quiet_ask _) fun _ => .then (quiet_modify fun _ => rfl) fun _ => .ret fun _ _ => ⟨rfl, rfl, rfl, rfl⟩
/-- After the commit point the signers tag. -/
def Past (t : Task G) (h : Record G) : Prop := t.slots ≠ 0 → 18 ≤ h.log.rounds.length
theorem Past.taggers (u : Past t h) : t.signers = taggers t h.log.rounds.length := by
  unfold Sealed.taggers; split_ifs with e
  · rfl
  · exact signers_plain (by_contra fun z => e (u z))
include hG in
theorem does_early (fit : Sound strict t) (key c i) (p : PreCommit G (PrepResult G)) : ∀ h x L, Rec t h L → Along (Early t) (Passes t i) h.log.rounds.length p →
    Within 18 h.log.rounds.length p (fun _ _ => True) → Does strict L (early (D := D) dec t key c p h x) (18 - h.log.rounds.length) fun y L =>
      ∀ z ∈ y.getRight?, Rec t z.2.1 L ∧ Past t z.2.1 := by
  induction p with
  | done κ => exact fun _ _ _ r a _ => .ret fun _ u _ e => by cases e; exact ⟨r.mono u, fun z => (a.2.2 z).ge⟩
  | fail => exact fun h _ _ r _ _ => .map _ ((does_disclose hG fit r c).mono (Nat.zero_le _) fun _ _ _ _ => nofun)
  | ask z => exact z.elim
  | send s f ih =>
    intro h x L r a e
    rw [early]
    extract_lets j₁
    have u₁ (y) (L) (r : Rec t h L) (al : ∀ z ∈ y.getRight?, Alike h z.1) : Does strict L (j₁ y) (1 + (18 - (h.log.rounds.length + 1))) fun y L =>
        ∀ z ∈ y.getRight?, Rec t z.2.1 L ∧ Past t z.2.1 := by
      rcases y with y | ⟨h', m⟩
      · exact .ret fun _ _ => nofun
      have al := al _ rfl
      have len : h'.log.rounds.length = h.log.rounds.length := by rw [al.2.2.2]
      simp -zeta only [j₁]
      extract_lets b j₂
      have u₂ (q) : Does strict L (j₂ q) (1 + (18 - (h.log.rounds.length + 1))) fun y L => ∀ z ∈ y.getRight?, Rec t z.2.1 L ∧ Past t z.2.1 := by
        simp -zeta only [j₂]
        extract_lets v v' j₃
        have u₃ (names) : Does strict L (j₃ names) (1 + (18 - (h.log.rounds.length + 1))) fun y L => ∀ z ∈ y.getRight?, Rec t z.2.1 L ∧ Past t z.2.1 :=
          .ite (.ret fun _ _ => nofun) ((does_wrap (al.rec' r) ..).bind fun y L _ w => .ite (.map _ ((does_disclose hG fit w.1 c).mono (Nat.zero_le _) fun _ _ _ _ => nofun))
            ((ih _ _ y.1 y.2 L w.1 (by rw [w.2, len]; exact a.2 _ _) (by rw [w.2, len]; exact e.2 _ _)).mono (by rw [w.2, len]) fun _ _ _ => id))
        exact .ite (.then (quiet_unbound ..) u₃) (.then (quiet_ret _) u₃)
      refine .ite (.then ((quiet_oracles _).map _) u₂) (.ite (.then (quiet_ret _) u₂) ?_)
      clear_value j₂
      split
      exacts [.then (quiet_ret _) u₂, .then (quiet_drawn _) u₂, .then ((quiet_oracles _).map _) u₂, .then (quiet_ret _) u₂]
    have lt : h.log.rounds.length < 18 := e.1
    refine (Does.then (n := 0 + (1 + (18 - (h.log.rounds.length + 1)))) (quiet_give ..) fun w => .ite
      (Does.bind (Q := fun y _ => ∀ z ∈ y.getRight?, Alike h z.1) ?_ fun y _ u al => u₁ y _ (r.mono u) al)
      (Does.bind (Q := fun y _ => ∀ z ∈ y.getRight?, Alike h z.1) (.map _ ((does_opened hG dec fit r rfl ..).mono le_rfl fun y _ _ _ z m => ?_))
        fun y _ u al => u₁ y _ (r.mono u) al)).mono (by omega) fun _ _ _ => id
    · unfold Record.dealt; dsimp only; split_ifs
      · exact .ret fun _ _ => nofun
      · exact .map _ ((does_salted _).mono le_rfl fun _ _ _ u _ m => by cases m; exact u)
    · cases y
      · cases m
      · cases m; exact ⟨rfl, rfl, rfl, rfl⟩
include hG in
theorem does_late (fit : Sound strict t) (i c phase d) (p : PostCommit G β) : ∀ k h x opens due L, Rec t h L → Past t h → Within d k p (fun _ _ => True) →
    Does strict L (late (D := D) dec t i c phase p h x opens due) (if phase = none then d - k else 0) fun y L => ∀ z ∈ y.getRight?, Rec t z.2 L ∧ Past t z.2 := by
  have last (p : Option β) (h x L n) (r : Rec t h L) (u : Past t h) : Does strict L (do
      let y := sorted t.signers t.parties (← give t.signers false c x) fun _ _ => True
      pure (if y.disputes ≠ [] then .inl { disputes := y.disputes } else .inr (p, h)) : Coordinator D (Finding G ⊕ Option β × Record G)) n
      fun y L => ∀ z ∈ y.getRight?, Rec t z.2 L ∧ Past t z.2 :=
    .then (quiet_give ..) fun _ => .ret fun _ v z m => by
      split_ifs at m <;> cases m
      exact ⟨r.mono v, u⟩
  induction p with
  | done b => exact fun _ _ _ _ _ _ r u _ => last _ _ _ _ _ r u
  | fail => exact fun _ _ _ _ _ _ r u _ => last _ _ _ _ _ r u
  | ask z g ih => exact fun k _ _ _ _ _ r u e => .then (quiet_oracles _) fun y => ih y k _ _ _ _ _ r u (e y)
  | send s g ih =>
    intro k h x opens due L r u e
    rw [late]
    extract_lets j₁
    have lt : k < d := e.1
    have u₁ (y) (L) (r : Rec t h L) : Does strict L (j₁ y) (if phase = none then d - k else 0) fun y L => ∀ z ∈ y.getRight?, Rec t z.2 L ∧ Past t z.2 := by
      rcases y with y | m
      · exact .ret fun _ _ => nofun
      simp only [j₁]
      refine .ite (.ret fun _ _ => nofun) ?_
      split
      swap; · exact .ret fun _ _ => nofun
      refine .ite (.ret fun _ v _ m => by cases m; exact ⟨r.mono v, u⟩) ?_
      cases phase with
      | none => exact ((does_wrap r ..).bind fun y _ _ w => ih _ _ (k + 1) _ _ _ _ _ w.1 (fun z => by have := u z; omega) (e.2 _ _)).mono (by simp; omega) fun _ _ _ => id
      | some n =>
        exact Does.bind (k := 0) (n := 0) (Q := fun y L' => Rec t y.1 L' ∧ Past t y.1) (.ret fun _ v => ⟨r.mono v, u⟩) fun y _ _ w =>
          ih _ _ (k + 1) _ _ _ _ _ w.1 w.2 (e.2 _ _)
    refine .then (quiet_give ..) fun w => .ite (((does_opened hG dec fit r u.taggers ..).bind fun y _ v _ => u₁ y _ (r.mono v)).mono (by omega) fun _ _ _ => id)
      (.then (quiet_ret _) fun y => u₁ y _ r)
include hG in
theorem does_phases (fit : Sound strict t) (r : Rec t h L₀) (u : Past t h) (pub i c) (n : ℕ) : ∀ p signed L, L₀ ⊆ L →
    Does strict L (phases (D := D) dec t pub i c h n p signed) 0 fun _ _ => True := by
  induction n with
  | zero => exact fun _ _ _ _ => .done _
  | succ n ih =>
    intro p signed L v
    rw [phases]
    refine .then (quiet_ask _) fun _ => ?_
    split
    swap; · exact .done _
    refine (does_late hG dec fit i c (some n) 6 _ 0 _ _ _ _ _ (r.mono v) u (within_signing _ _ _)).bind (n := 0) fun y L' v' _ => ?_
    split
    exacts [.done _, .then (quiet_ask _) fun _ => ih _ _ _ (List.Subset.trans v v')]
include hG in
theorem does_batch (pub S i key) {K : Size} (hK : 4 ≤ K.attempts) (hi : i ∈ S) (n L) : Does strict L (batch (D := D) dec pub S i key K n) 21 fun _ _ => True := by
  have first : Within 18 1 (match (Task.batch S.toFinset key K).plan.party (.batch S.toFinset key K) i with | .send _ k => k {} 0 | p => p) fun _ _ => True :=
    (within_party (t := .batch S.toFinset key K) rfl hK i).2 {} 0
  have along : Along (Early (.batch S.toFinset key K)) (Passes (.batch S.toFinset key K) i) 1
      (match (Task.batch S.toFinset key K).plan.party (.batch S.toFinset key K) i with | .send _ k => k {} 0 | p => p) :=
    (along_party (t := .batch S.toFinset key K) rfl (List.mem_toFinset.2 hi)).2 {} 0
  unfold batch; dsimp only
  refine .then (quiet_ask _) fun a => .then (quiet_modify fun _ => rfl) fun _ => (does_gather ..).bind (n := 21) fun w L _ said => ?_
  split
  · exact .done _
  rename_i none
  have fit : Sound strict (.batch S.toFinset key K) := fun z => or_iff_not_imp_right.2 fun e => by
    obtain ⟨j, hj, c⟩ : ∃ j ∈ (Task.batch S.toFinset key K).parties, j ∉ G.corrupt := by simpa using e
    have := (Sure.sorted_none none hj).2.2
    cases e' : w j <;> rw [e'] at this <;> first | exact said z j c _ _ _ _ rfl e' | cases this
  refine .then (quiet_point fun _ => rfl) fun _ => (does_hash fun _ => rfl).bind (n := 1 + ((18 - 1) + (2 + 0))) fun rid L₁ _ a =>
    (does_hash fun _ => rfl).bind fun th L₂ v b => Does.bind (k := 18 - 1) (Q := fun y L => ∀ z ∈ y.getRight?, Rec (.batch S.toFinset key K) z.2.1 L ∧ Past (.batch S.toFinset key K) z.2.1) ?_ fun y L₃ _ u => ?_
  · exact does_early hG dec fit key _ i _ _ _ _ ⟨_, [], .first (List.mem_map.2 ⟨_, v a, rfl⟩) (List.mem_map.2 ⟨_, b, rfl⟩), rfl⟩ along first
  rcases y with y | ⟨κ, h, x⟩
  · exact .done _
  refine (does_late hG dec fit i _ .none 2 _ 0 _ _ _ _ _ (u _ rfl).1 (u _ rfl).2 (within_load _ _ _)).bind fun y L₄ _ u => ?_
  split
  exacts [does_phases hG dec fit (u _ rfl).1 (u _ rfl).2 _ _ _ _ _ _ _ (List.Subset.refl _), .done _]
include hG in
theorem does_lifetime (pub key) {K} (hK : 4 ≤ K) (n : ℕ) : ∀ p L, Does strict L (lifetime (D := D) dec pub key K n p) (21 * n) fun _ _ => True := by
  induction n with
  | zero => exact fun _ _ => .done _
  | succ n ih =>
    intro p L
    rw [lifetime]
    refine .then (quiet_ask _) fun a => ?_
    split
    swap; · exact .done _
    rename_i p₁ i W e
    have e1 : (p.pick key.committee a.search).1 = p₁ := congrArg Prod.fst e
    have hi : i ∈ (p₁.widen key.committee (i :: W)).1 :=
      (Packed.Bound.widen_between p₁ (e1 ▸ (Packed.Bound.pick_prefix (congrArg Prod.snd e)).1)).1.subset List.mem_cons_self
    exact ((does_batch hG dec pub _ i key (by dsimp only; split_ifs <;> omega) hi n L).bind fun _ L' _ _ => (ih _ L').bind (n := 0) fun _ _ _ _ => .done _).mono
      (by omega) fun _ _ _ => id

/-! ## The joined program -/
def noting (B : Cheaters D) : (x : Threshold.Move (layered D) ⊕ Held G × Seen G V) → B.σ × Traces G →
    Prog (Threshold.Move (layered D)) Threshold.Move.Reply (Two Threshold.Move.Reply (fun _ => Answer G) x × B.σ × Traces G)
  | .inl x, s => .ask x fun y => .ret (y, s.1, hashed x y ++ s.2)
  | .inr x, s => do
    let y ← B.act x s.1
    x.2.salt.elim (pure (y.1, y.2, s.2)) fun _ => (fun v => ({ y.1 with salt := v }, y.2, s.2)) <$> sample (unif Dig)
def whole (n : ℕ) (z : Start D) : Coordinator D (KeyInfo × Selector G × List (List (Party G) × Finding G)) := do
  let a ← askCorrupt {}; pure (a.key, ← lifetime dec z.1.1 a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n {})
theorem traced_eq (B : Cheaters D) (n z) : B.traced dec n z = (fun y => (((y.1.1.1, y.1.1.2.1, y.1.1.2.2, y.1.2.missed), y.1.2.read), y.2.2)) <$>
    (whole dec n z {}).serve (noting B) (B.first z, []) := by
  unfold Cheaters.traced
  refine congrArg (_ <$> Prog.serve · _ _) (funext fun x => funext fun s => ?_)
  rcases x with x | x <;> rfl
theorem unnoted (B : Cheaters D) (p : Code D α) (s) : (fun y => (y.1, y.2.1)) <$> p.serve (noting B) s = p.serve (Sure.cheat B) s.1 := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b s)
  | ask x k ih =>
    rcases x with x | x
    · exact congrArg _ (funext fun y => ih y _)
    · show (B.act x s.1 >>= _ >>= _ >>= _ : Prog _ _ _) = B.act x s.1 >>= _ >>= _
      simp only [LawfulMonad.bind_assoc]
      refine congrArg _ (funext fun y => ?_)
      cases x.2.salt
      exacts [ih _ _, congrArg (Prog.draw _) (funext fun v => ih _ _)]
theorem drops : Drops := fun G V D dec B n z => by
  rw [traced_eq, Sure.joined_eq, Functor.map_map]
  have := unnoted B (whole dec n z {}) (B.first z, [])
  refine Eq.trans ?_ (congrArg _ this)
  rw [Functor.map_map]
theorem Tally.unmap {Q : Type} {R : Q → Type} {c : Q → Bool} {w} {p : Prog Q R α} {f : α → β} {P} (h : Tally c w (f <$> p) k P) : Tally c w p k fun a => P (f a) := by
  induction p generalizing k with
  | ret a => exact h
  | draw q g ih => exact fun b => ih b (h b)
  | ask x g ih => exact fun r => ih r (h r)
theorem tally_traced (B : Cheaters D) (n z) : Tally (!·.isOracle) G.n (B.traced dec n z) 0 fun y k => y.1.2.length ≤ k :=
  Tally.unmap (f := Prod.fst) (P := fun (y : RunSummary G × List (Read G)) k => y.2.length ≤ k) (by rw [drops]; exact tally_joined dec B n z)
include hG in
theorem does_whole (n z) : Does strict [] (whole (D := D) dec n z) (21 * n) fun _ _ => True :=
  .then (quiet_ask _) fun _ => (does_lifetime hG dec _ _ (by split_ifs with e; exacts [by simp at e; omega, le_rfl]) n _ _).bind (n := 0) fun _ _ _ _ => .done _
theorem Cert.leaves (B : Cheaters D) {p : Code D α} {Q : α → Traces G → Prop} (h : Cert False p L Q) (σ) :
    Leaves (fun y => Q y.1 y.2.2) (p.serve (noting B) (σ, L)) := by
  induction p generalizing L σ with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b) σ
  | ask x k ih =>
    rcases x with x | x
    · exact fun r => ih r (h r nofun) σ
    · refine Hop.Rule.leaves_bind (P := fun y => y.2.2 = L) (Hop.Rule.leaves_bind (Hop.Rule.leaves_true _) fun y _ => ?_) fun ⟨a, σ', _⟩ e => by
        cases e; exact ih a (h a) σ'
      cases x.2.salt
      exacts [rfl, fun _ => rfl]
include hG in
/-- The log has at most 21 entries for each batch. -/
theorem short_traced (B : Cheaters D) (n z) : Leaves (·.2.length ≤ 21 * n) (B.traced dec n z) := by
  rw [traced_eq]
  exact Hop.Rule.leaves_bind (((does_whole hG dec n z).out {} [] (List.Subset.refl _) nofun).leaves B _) fun _ u => show _ ≤ _ by simpa using u.2.1
theorem plaus (o : Table G) (x) (z : Sure.St D) : Plaus x (Sure.does o x z).1 := by
  rcases x with _ | ⟨i, run, _ | ⟨p, t, src⟩ | _ | _⟩ | _ | _ <;> try trivial
  rintro ⟨u, e⟩
  by_cases c : z.1.log.Corrupt i
  · have : (Sure.does o (.step i run (.inr (.start p t src))) z).1 = none := by
      unfold Sure.does; rw [Model.answer, if_neg fun v => v.1 c]; rfl
    rw [this] at e; cases e
  rw [Sure.does_on (x := .inr (.start p t src)) c nofun] at e
  by_contra n
  have : Seen.stepAt o z.1 i (.inr (.start p t src)) = ((.nothing, none), (z.1.state i).2) := by
    unfold Seen.stepAt; rw [Desk.step, if_neg fun v => n v.2.1]; rfl
  rw [this] at e; cases e
def Truthful (o : Table G) (L : Traces G) : Prop := ∀ x ∈ L, x.2 = o (.inr (.hash x.1))
theorem Cert.sound {o : Table G} (B : Cheaters D) {p : Code D α} {Q : α → Traces G → Prop} (h : Cert True p L Q) (u : Truthful o L) (σ) (z : Config (layered D)) :
    ∀ r ∈ (fixed o ((p.serve (noting B) (σ, L)).serve (model D).answer z)).support, Q r.1.1 r.1.2.2 ∧ Truthful o r.1.2.2 := by
  induction p generalizing L σ z with
  | ret a => intro r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact ⟨h, u⟩
  | draw p k ih =>
    intro r hr
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ih b (h b) u σ z r hr
  | ask x k ih =>
    intro r hr
    rw [Prog.serve, show ∀ (p : Prog _ _ _) f, Prog.bind p f = p >>= f from fun _ _ => rfl, Sure.serve_then, Hop.fixed_bind] at hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    rcases x with x | x
    · rw [noting, Prog.serve, show ∀ (p : Prog _ _ _) f, Prog.bind p f = p >>= f from fun _ _ => rfl, Hop.fixed_bind, Sure.fixed_answer, PMF.pure_bind] at hy
      cases (PMF.mem_support_pure_iff ..).1 hy
      refine ih _ (h _ fun _ => plaus o x (z, [])) (fun a m => (List.mem_append.1 m).elim (fun m => ?_) (u a)) σ _ r hr
      rcases x with (_ | (_ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ <;> first | (cases List.mem_singleton.1 m; rfl) | exact absurd m List.not_mem_nil
    · rw [noting, Sure.serve_then, Hop.fixed_bind] at hy
      obtain ⟨v, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
      have e : y.1.2.2 = L := by
        cases hs : x.2.salt <;> rw [hs] at hy
        · cases (PMF.mem_support_pure_iff ..).1 hy; rfl
        · obtain ⟨w, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
          cases (PMF.mem_support_pure_iff ..).1 hy; rfl
      exact ih y.1.1 (h _) u y.1.2.1 y.2 r (by rw [← e]; exact hr)
theorem mem_bind' {Q : Type} {R : Q → Type} {g : (x : Q) → R x} {p : Prog Q R α} {k : α → Prog Q R β} {b : β} (h : b ∈ (fixed g (p >>= k)).support) :
    ∃ a ∈ (fixed g p).support, b ∈ (fixed g (k a)).support := by rw [Hop.fixed_bind] at h; exact (PMF.mem_support_bind_iff ..).1 h
theorem certified : Certified := fun G V D dec B n o hG y hy => by
  obtain ⟨⟨pub, st, sh⟩, -, hy⟩ := mem_bind' hy
  dsimp only at hy
  rw [traced_eq, show ∀ {β γ : Type} (f : β → γ) (p : Prog _ _ β), f <$> p = p >>= fun a => pure (f a) from fun _ _ => rfl, Sure.serve_then, Hop.fixed_bind] at hy
  obtain ⟨u, hu, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
  cases (PMF.mem_support_pure_iff ..).1 hy
  have := ((does_whole (strict := True) hG dec n _).out {} [] (List.Subset.refl _) fun _ => nofun).sound B nofun _ _ u hu
  exact ⟨this.2, this.1.2.2.1 trivial⟩
end MoulinMajority.Sealed.Identify.Seek
