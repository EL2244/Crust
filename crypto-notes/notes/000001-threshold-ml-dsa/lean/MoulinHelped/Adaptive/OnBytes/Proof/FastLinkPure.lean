-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.LinkPure`.
import MoulinHelped.Adaptive.OnBytes.Proof.LinkPureFresh
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Fast.Link
attribute [local instance] MoulinHelped.Adaptive.OnBytes.Linking.noBad
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Byte MoulinHelped.Adaptive.OnBytes.Byte MoulinHelped.Adaptive.OnBytes.Linking MoulinHelped.Adaptive.OnBytes.Linking.Keep MoulinHelped.Adaptive.OnBytes.Linking.Pure
variable {G : Setup} {k : Kit G} {g : Fix'} {s : Wires G} {σ : Mach G}
variable {t t' : Task G} {p p' nb nb' : List Bytes} {rid rid' y y' : Bytes} {n n' tr tr' st st' : ℕ} {past past' : List (Broadcast G)}

theorem chain_count (c : Chain g s σ t p nb rid y n tr st past) : past.length = if tr = 0 then n else n + 1 := by
  induction c with
  | base => simp
  | pass _ hk _ ih => exact after_length hk ih
  | view _ _ _ _ _ _ _ _ _ _ _ ih => rw [List.length_cons, ih]; split_ifs <;> omega
  | wave ts msg _ _ _ c _ _ _ ih => rw [List.length_cons, ih, if_pos rfl, if_neg (mt List.length_eq_zero_iff.1 c)]
theorem pass_count (c : Chain g s σ t p nb rid y 18 0 0 past) (hk : t.slots ≠ 0) : (Transcript.afterCommit ⟨t, past⟩).past.length = 17 :=
  after_length hk (chain_count c)
theorem chain_origin (c : Chain g s σ t p nb rid y n tr st past) :
    ∃ t₀, Reads s σ p t₀ ∧ (t₀ = t ∨ t₀.slots ≠ 0 ∧ t = t₀.afterCommit ∧ 17 ≤ past.length) := by
  induction c with
  | base _ _ r => exact ⟨_, r.2, .inl rfl⟩
  | view _ _ _ _ _ _ _ _ _ _ _ ih => exact ih.imp fun _ u => ⟨u.1, u.2.imp_right fun v => ⟨v.1, v.2.1, by simp; omega⟩⟩
  | wave _ _ _ _ _ _ _ _ _ ih => exact ih.imp fun _ u => ⟨u.1, u.2.imp_right fun v => ⟨v.1, v.2.1, by simp; omega⟩⟩
  | pass c hk _ ih =>
    obtain ⟨t₀, r, rfl | v⟩ := ih
    · exact ⟨_, r, .inr ⟨hk, rfl, (after_length hk (chain_count c)).ge⟩⟩
    · exact absurd (v.2.1 ▸ t₀.after_k) hk
theorem packed_reads (c : Chain g s σ t p nb rid y n tr st past) (hk : t.slots ≠ 0) : Reads s σ p t := by
  obtain ⟨t₀, r, rfl | v⟩ := chain_origin c
  exacts [r, absurd (v.2.1 ▸ t₀.after_k) hk]
theorem chain_rid (c : Chain g s σ t p nb rid y n tr st past) : ∀ r ∈ past.getLast?, r.sid = fun n : Fin 64 => rid.getD n 0 := by
  induction c with
  | base => simp
  | @view _ _ _ _ _ _ past _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    cases past with
    | nil => rintro _ ⟨⟩; exact marked_rid ..
    | cons a l => rwa [List.getLast?_cons_cons]
  | @wave t _ _ n past _ _ _ c a _ _ _ _ _ ih =>
    cases past with
    | nil => have := chain_count c; have := passAt_pos (t := t); simp at *; omega
    | cons a l => rwa [List.getLast?_cons_cons]
  | @pass t _ past c hk _ ih =>
    have l : past.length = 18 := chain_count c
    simp only [Transcript.afterCommit, if_neg hk, List.getLast?_reverse]
    rw [← List.head?_reverse] at ih
    have : past.reverse.length = 18 := by simpa using l
    revert ih this; generalize past.reverse = L
    rcases L with _ | ⟨a, L⟩ <;> simp +contextual
def blank (g : Fix') (i : Party G) (t : Task G) (rid : Bytes) : Broadcast G :=
  commonAt g i t ⟨[], []⟩ 4 rid [] fun j => .inr (integer (Cut.bytes ⟨[], []⟩ j))
theorem chain_blank (c : Chain g s σ t p nb rid y n tr st past) (hk : t.slots ≠ 0) (i : Party G) :
    ∀ j, j = 3 ∨ j = 4 → ∀ r ∈ past.reverse[j]?, r = blank g i t rid := by
  induction c with
  | base => simp
  | wave _ _ _ _ _ _ _ _ z => exact absurd z hk
  | @pass t => exact absurd t.after_k hk
  | @view t _ _ n tr st past _ i' live taken cs common nonces a b c d _ ih =>
    intro j hj r m
    obtain rfl := chain_packed a hk
    obtain rfl := c.plain
    have l : past.length = n := chain_count a
    rw [List.reverse_cons] at m
    rcases lt_or_ge j n with u | u
    · exact ih hk j hj r (by rwa [List.getElem?_append_left (by simpa [l] using u)] at m)
    rw [List.getElem?_append_right (by simpa [l] using u), List.getElem?_singleton] at m
    split_ifs at m with v
    · obtain rfl : j = n := by simp [l] at v; omega
      cases m
      have e : csOf t (fieldsAt t j 0 st live taken (kindOf past j 0 st)) common = (cutBy [] common).map ([] : List _).zip := by
        obtain ⟨S, key, K, k, w, T, rfl⟩ := Task.packed hk
        rcases hj with rfl | rfl <;> simp [csOf, fieldsAt, Task.rounds, Field.common]
      rw [e] at b
      obtain ⟨q, b', rfl⟩ := Option.map_eq_some_iff.1 b
      obtain rfl : common = [] := List.length_eq_zero_iff.1 (cut_length b')
      rw [if_neg (by omega)] at d; subst d
      rcases hj with rfl | rfl <;> rfl
    · cases m
theorem after_inj (hk : t.slots ≠ 0) (l : past.length = 18) (l' : past'.length = 18)
    (b : ∀ j, j = 3 ∨ j = 4 → past.reverse[j]? = past'.reverse[j]?)
    (e : (Transcript.afterCommit ⟨t, past⟩).past = (Transcript.afterCommit ⟨t, past'⟩).past) : past = past' := by
  simp only [Transcript.afterCommit, if_neg hk, List.reverse_inj] at e
  obtain ⟨e1, e2⟩ := List.append_inj e (by simp [l, l'])
  refine List.reverse_injective (List.ext_getElem? fun j => ?_)
  rcases lt_or_ge j 3 with u | u
  · simpa [List.getElem?_take, u] using congrArg (·[j]?) e1
  rcases lt_or_ge j 5 with v | v
  · exact b j (by omega)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le v
    simpa [List.getElem?_drop] using congrArg (·[j]?) (List.cons.inj e2).2

variable (F : Firm k g s σ) (ne : ¬ Excused σ)
include F ne
theorem turned (c : Chain g s σ t p nb rid y n tr st past) (c' : Chain g s σ t' p' nb' rid y' n' tr' st' past') (hk : t'.slots ≠ 0)
    (e : t = t'.afterCommit) (l : past.length < 17) : False := by
  obtain ⟨t₀, r, rfl | v⟩ := chain_origin c
  · exact hk ((rid_inj F ne r (packed_reads c' hk) c c').1 ▸ (e ▸ t'.after_k : t₀.slots = 0))
  · omega
theorem chain_fun (h : Chain g s σ t p nb rid y n tr st past) (h' : Chain g s σ t' p' nb' rid y' n' tr' st' past') (et : t = t')
    (ep : past = past') : y = y' := by
  induction h generalizing t' y' n' tr' st' past' with
  | base =>
    cases h' with
    | base => rfl
    | pass c hk => have := pass_count c hk; rw [← ep] at this; cases this
    | _ => cases ep
  | view i live taken cs common nonces a _ c _ _ ih =>
    cases h' with
    | base => cases ep
    | view i' live' taken' cs' common' nonces' a' _ c' =>
      obtain ⟨e1, e2⟩ := List.cons.inj ep
      obtain rfl := ih a' et e2
      obtain ⟨rfl, rfl⟩ := marked_inj (c := common) (c' := common') rfl rfl e1
      exact hashed_fun F c.2 c'.2
    | wave ts msg a' _ _ u => exact absurd (List.map_eq_nil_iff.1 ((congrArg (·.request.1) (List.cons.inj ep).1).symm.trans (congrArg (·.1) (marked_wave ..)))) u
    | pass a' hk =>
      have := pass_count a' hk; rw [← ep, List.length_cons] at this
      exact (turned F ne a a' hk et (by omega)).elim
  | wave ts msg a _ _ u l c _ ih =>
    cases h' with
    | base => cases ep
    | view => exact absurd (List.map_eq_nil_iff.1 ((congrArg (·.request.1) (List.cons.inj ep).1).trans (congrArg (·.1) (marked_wave ..)))) u
    | wave ts' msg' a' _ _ _ l' c' =>
      obtain ⟨e1, e2⟩ := List.cons.inj ep
      obtain rfl := ih a' et e2
      obtain rfl : ts = ts' := by rw [l.2, l'.2]; exact congrArg (fun r : Broadcast G => counted r.request.1) e1
      obtain rfl : msg = msg' := congrArg (·.request.2) e1
      obtain rfl := congrArg (·.fast) e1
      exact hashed_fun F c c'
    | pass a' hk =>
      have := pass_count a' hk; rw [← ep, List.length_cons] at this
      exact (turned F ne a a' hk et (by omega)).elim
  | pass a hk _ ih =>
    have l := pass_count a hk
    cases h' with
    | base => rw [ep] at l; cases l
    | view _ _ _ _ _ _ a' => rw [ep, List.length_cons] at l; exact (turned F ne a' a hk et.symm (by omega)).elim
    | wave _ _ a' => rw [ep, List.length_cons] at l; exact (turned F ne a' a hk et.symm (by omega)).elim
    | pass a' hk' =>
      obtain rfl := (rid_inj F ne (packed_reads a hk) (packed_reads a' hk') a a').1
      obtain ⟨i, -⟩ := (chain_ok a).2.1
      refine ih a' rfl (after_inj hk (chain_count a) (chain_count a') (fun j hj => ?_) ep)
      have one {past : List (Broadcast G)} {x} (l : past.length = 18) (b : ∀ r ∈ past.reverse[j]?, r = x) : past.reverse[j]? = some x := by
        rw [List.getElem?_eq_getElem (by simp [l]; omega)] at b ⊢; rw [b _ rfl]
      rw [one (chain_count a) (chain_blank a hk i j hj), one (chain_count a') (chain_blank a' hk i j hj)]
variable {l l' : Link G} {d d' : Transcript G}
theorem digests_fun (h : Digests g s σ l d) (h' : Digests g s σ l' d) (w : l.attempts ≠ 0) : l.digest = l'.digest := by
  obtain ⟨a, -, nb, c⟩ := h; obtain ⟨a', -, nb', c'⟩ := h'
  have n := chain_count c; rw [if_neg w] at n
  obtain ⟨r, m⟩ : ∃ r, d.past.getLast? = some r := ⟨_, List.getLast?_eq_some_getLast fun e => by simp [e] at n⟩
  have b := hashed_length F (chain_base c).2; have b' := hashed_length F (chain_base c').2
  have e : l.sid = l'.sid := List.ext_getElem (b.trans b'.symm) fun j u u' => by
    simpa [u, u'] using congrFun ((chain_rid c r m).symm.trans (chain_rid c' r m)) ⟨j, b ▸ u⟩
  exact chain_fun F ne c (e ▸ c') (a.symm.trans a') rfl

omit F ne in
theorem keeper_old {j} (h : j ∈ t.signers) : j ∈ t.parties := by
  cases t <;> first | exact (mem_filter.1 h).1 | cases h
omit F ne in
theorem mate_other (ok : l.task.Ok) {X : Finset (Party G)} {j} (h : j ∈ mates X l) : j ∈ others l ∧ j ∉ X := by
  simp only [mates, mem_erase, mem_sdiff] at h
  exact ⟨(mem_others ok).2 ⟨mem_union_left _ (keeper_old h.2.1), h.1⟩, h.2.2⟩
omit ne in
/-- The pair key with a fallen peer is open: it is plain bytes, or it is shown. -/
theorem open_of (S : Snap σ l) {j} (m : j ∈ others l) (f : j ∈ fl σ) : Open (sh σ) l j := by
  obtain ⟨e, a, b, -⟩ := keys_any F S m
  refine ⟨e, a, fun c u => ?_⟩
  subst u
  have bs : c ∈ (sh σ).shownKems := (Belongs.shown F (b c rfl)).2 (.inr f)
  exact (F.fell.told c).2 ⟨bs, (F.fell.pairs _ c a).1⟩
theorem pads_calm (S : Snap σ l) (D : Digests g s σ l d) (A : Agreed σ l) (w : l.attempts ≠ 0) (k0 : l.task.slots = 0)
    (np : l.party ∉ fl σ) (lf : l.fallen = fl σ) :
    σ.2.Pads σ.1.1 (sh σ) l ∧ ∀ y ∈ σ.2.pads, (padKey y.1 = padKey l ↔ y.2 = d) := by
  have M := S.here F
  have len {l d} (D : Digests g s σ l d) : l.digest.length = 64 := let ⟨_, c⟩ := D.2.2; chain_length F c
  refine ⟨fun _ => ⟨M.1, np, lf, ⟨len D, fun y my u => ?_, fun l' m' => wave_not_seal F ne D w (F.seals l' m')⟩, fun j m => ?_, fun j m => ?_⟩, fun y m => ?_⟩
  · obtain ⟨-, D', -, -, k0'⟩ := F.pads y my
    exact (digests_inj F ne (absurd k0') (absurd k0) D' D u).2.1
  · obtain ⟨m, c⟩ := mem_inter.1 m
    exact open_of F S ((mem_others M.1).2 ⟨mem_union_left _ (keeper_old m), fun e => np (e ▸ c)⟩) c
  · obtain ⟨o, c⟩ := mate_other M.1 m
    obtain ⟨a, e, b⟩ := keys_of F S o c
    refine ⟨⟨a, e, fun sk => ((Belongs.shown F b).1 sk).elim np c⟩, ⟨fun y my u => ?_, fun l' m' => wave_not_seal F ne D w (F.seals l' m')⟩,
      fun l' m' np' j' mj u => ?_⟩
    · obtain ⟨-, -, ⟨r, -, R⟩, -⟩ := F.firsts.1 y my
      obtain ⟨_, _, ch⟩ := R.chain
      exact wave_not_rid ne D w (u ▸ (chain_base ch).2)
    obtain ⟨d', S', D', k0'⟩ : ∃ d', Snap σ l' ∧ Digests g s σ l' d' ∧ l'.task.slots = 0 := by
      rcases List.mem_cons.1 m' with rfl | m'
      · exact ⟨d, S, D, k0⟩
      · obtain ⟨y, my, rfl⟩ := List.mem_map.1 m'
        exact ⟨y.2, (F.pads y my).1, (F.pads y my).2.1, (F.pads y my).2.2.2.2⟩
    obtain ⟨-, et, er, -⟩ := digests_inj F ne (absurd k0) (absurd k0') D D' u
    obtain ⟨o', c'⟩ := mate_other (S'.here F).1 mj
    refine ⟨et, fun v => ?_, ?_⟩
    · obtain ⟨a', e', b'⟩ := keys_of F S' o' c'
      obtain rfl : a = a' := by simpa [e, e'] using v
      rcases belongs_fun F b b' with ⟨x1, x2⟩ | ⟨x1, x2⟩
      exacts [.inl ⟨x1.symm, x2.symm⟩, .inr ⟨x2.symm, x1.symm⟩]
    obtain ⟨y', my', -, z1, z2, z3, -⟩ := S'
    rintro (⟨x1, rfl⟩ | ⟨rfl, rfl⟩)
    · obtain ⟨y, my, -, v1, v2, v3, -⟩ := S
      obtain rfl := first_eq F my my' (first_rid F ne my my' (v2.trans (er.trans z2.symm)))
        ((stat_eq v1).1.trans (x1.symm.trans (stat_eq z1).1.symm))
      unfold pairOf; rw [← v3, z3]
    · obtain ⟨y, my, v1, v2, v3⟩ := A _ o c
      obtain rfl := first_eq F my my' (first_rid F ne my my' (v2.trans (er.trans z2.symm))) (v1.trans (stat_eq z1).1.symm)
      unfold pairOf at v3 ⊢; rw [v3, z3]
  · obtain ⟨-, D', -, w', k0'⟩ := F.pads y m
    refine ⟨fun e => ?_, fun e => ?_⟩
    · refine (digests_inj F ne (absurd k0') (absurd k0) D' D (List.ext_getElem ((len D').trans (len D).symm) fun j u u' => ?_)).1
      simpa [padKey, u, u'] using congrFun (congrArg (·.2.2) e) ⟨j, len D' ▸ u⟩
    · subst e
      unfold padKey; rw [digests_fun F ne D' D w', ← D'.1, D.1]
theorem seal_task {l l' : Link G} (h : SealOk σ l) (h' : SealOk σ l') (e : l.ctx = l'.ctx) : l.task = l'.task := by
  have sd := seal_rid ne h h' e
  obtain ⟨-, -, ⟨y, my, -, -, v2, -, -, -, t⟩, z⟩ := h; obtain ⟨-, -, ⟨y', my', -, -, v2', -, -, -, t'⟩, z'⟩ := h'
  have ey := first_rid F ne my my' (v2.trans (sd.trans v2'.symm))
  have et : y.2.2.task = y'.2.2.task := by
    obtain ⟨-, -, ⟨r, b, -⟩, -⟩ := F.firsts.1 y my; obtain ⟨-, -, ⟨r', b', -⟩, -⟩ := F.firsts.1 y' my'
    have := b.symm.trans (ey.trans b'); exact congrArg (·.1) this
  rcases t with t | ⟨k1, t, -⟩ <;> rcases t' with t' | ⟨k1', t', -⟩
  · rw [t, t', et]
  · exact absurd (t ▸ z) (by rw [et]; exact k1')
  · exact absurd (t' ▸ z') (by rw [← et]; exact k1)
  · rw [t, t', et]
theorem seals_calm (S : Snap σ l) (u : SealOk σ l) (tr : l.task.attempts ≠ 0) (np : l.party ∉ fl σ) (lf : l.fallen = fl σ)
    (un : ∀ l' ∈ σ.2.seals, l'.first ≠ l.first) : σ.2.Seals σ.1.1 (sh σ) l := by
  have M := S.here F
  have nw : l.task.receivers = ∅ := by revert tr; cases l.task <;> simp [Task.attempts, Task.receivers]
  have o {j} (m : j ∈ l.task.parties) (n : j ≠ l.party) : j ∈ others l := (mem_others M.1).2 ⟨mem_union_left _ m, n⟩
  refine ⟨let ⟨_, ⟨_, _, c⟩, _⟩ := u; hashed_length F c, nw, np, lf, fun j m => ?_, fun y my e => ?_, fun y my e => ?_,
    ⟨M.1, by simpa [nw] using M.2, fun l' m e => ⟨seal_rid ne (F.seals l' m) u e, seal_task F ne (F.seals l' m) u e, by
      have M' := (F.seals l' m).2.2.1.here F; rw [seal_task F ne (F.seals l' m) u e, nw] at M'; simpa using M'.2⟩⟩, ?_⟩
  · obtain ⟨m, c⟩ := mem_inter.1 m
    exact open_of F S (o m fun e => np (e ▸ c)) c
  · obtain ⟨-, -, ⟨r, -, R⟩, -⟩ := F.firsts.1 y my
    obtain ⟨_, _, ch⟩ := R.chain
    exact seal_not_rid ne u (e ▸ (chain_base ch).2)
  · exact wave_not_seal F ne (F.pads y my).2.1 (F.pads y my).2.2.2.1 u e.symm
  obtain ⟨y, my, y1, ⟨e1, -, tn⟩, e2, e3, r, -, R⟩ := snap_ready F S
  have M₀ := made_stat F R.origin
  have bt : ∃ S key K, y.2.2.task = .batch S key K := by
    rcases tn with e | ⟨hk, -⟩
    · rw [← e]; revert tr; cases l.task <;> simp [Task.attempts]
    · obtain ⟨S, key, K, k, w, T, e⟩ := Task.packed hk; exact ⟨_, _, _, e⟩
  obtain ⟨S', key, K, bt⟩ := bt
  refine ⟨y, my, y1, e1, e2, by rw [bt]; rfl, un, fun j m => ?_⟩
  obtain ⟨n, m⟩ := mem_erase.1 m; obtain ⟨m, c⟩ := mem_sdiff.1 m
  refine ⟨tn.others e1 (o m n), ⟨fun a => ?_, c, fun h => np (e1 ▸ h)⟩, by unfold pairOf; rw [e3], fun x px => ?_⟩
  · rcases R.keys.2 j (R.keys.1 a) with ⟨f, -⟩ | ⟨x, -, -, -, na, -⟩
    · exact c f
    · refine na (fun tg => ?_) a
      have := ((mem_targets M₀.ok).1 tg).2
      rw [bt] at this; exact this
  · obtain ⟨a, e, b⟩ := keys_of F S (o m n) c
    rw [e] at px; cases px
    exact fun sk => ((Belongs.shown F b).1 sk).elim np c
end MoulinHelped.Adaptive.OnBytes.Fast.Link
namespace MoulinHelped.Adaptive.OnBytes.Linking.Keep
theorem sealsCalm : SealsCalm := fun _ _ _ _ _ _ F ne _ S u tr np lf un => Fast.Link.seals_calm F ne S u tr np lf un
theorem padsCalm : PadsCalm := fun _ _ _ _ _ _ F ne _ _ S D A w k0 np lf => Fast.Link.pads_calm F ne S D A w k0 np lf
end MoulinHelped.Adaptive.OnBytes.Linking.Keep
