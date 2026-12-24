import Rime.Estimates.Proof.Recorded.WitRun
import Rime.Estimates.Repair.Proof.Recorded.Last
import Rime.Estimates.Repair.Proof.Recorded.WitMoves
import Rime.Estimates.Repair.Proof.Recorded.WitSpec
import Rime.Estimates.Repair.Witness.Live.KeyWin
import Rime.Estimates.Witness.Live.RowGood
import Rime.Estimates.Witness.Live.SignJoin
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Recorded
open Rime.Estimates.Recorded
variable [Caps]
open Classical Function Common Finset
open Shared.Games Shared.GamesRime
open Rime.Live (Goes onGame fine forged forged_exists p0 fine_ne)
open Rime.Estimates.Masked (setting)
open Rime.Estimates.Live (Good rowW sess0 sess_support row row_mem row_hinted row_good row_coins honest)
open Rime.Estimates.Live.Sign (Coins Move serves ready_row rowed)
open Rime.Estimates.Repair.Live
open Rime.Estimates.Repair.Live.Sign
attribute [local irreducible] keyCheck gaussianSample accept fine Masked.ready Masked.rest
theorem judges_of {G : Setting} {T : Signer G} (tb : (z : Ora T) → z.Ans) (htb : ∀ z, tb z ∈ (Ora.law z).support) {y l s f N a b}
    (h₀ : y ∈ (fixed (onGame tb) ((Repair.game T .released).first ())).support) (go : Goes tb answer y.2 l s)
    (hv : Hop.eval tb (ending (new T N) f s) = a) (hw : Hop.eval tb (ending (new T Released) f s) = b) : Judges T l f N a b := by
  have last (N : Notion G) : Hop.eval tb (ending (new T N) f s) ∈ (fixed (onGame tb) ((game T N).last f s)).support := by
    show _ ∈ (fixed (onGame tb) (lower (ending (new T N) f s))).support
    rw [Rime.Live.fixed_lower, fixed_eval _ (noDraw_ending (n_new N) ..)]; exact (PMF.mem_support_pure_iff _ _).2 rfl
  rw [Judges, Live.Sign.script_eq]
  exact Rime.Live.mem_aside _ tb htb _ _ (Rime.Live.mem_bind h₀ (Rime.Live.mem_bind (Rime.Live.Sign.goes_lower go).mem
    (Rime.Live.mem_bind (hv ▸ last N) (Rime.Live.mem_bind (hw ▸ last Released) (Rime.Live.mem_pure _ _)))))
export Rime.Estimates.Recorded (mem_under)
section
variable {G : Setting} {T : Signer G} {tb : (z : Ora T) → z.Ans} (hf : ∀ y, tb (.f y) = fine)
include hf
omit [Caps] in
theorem point_fine (k msg) : ∃ x, Hop.eval tb (pointOf (fips (T := T)) k msg (forged fine)) = some x := by
  simp [pointOf, forged, (forged_exists fine).choose_spec, verify, recompute, digest, size, centred, fips, hf]
theorem head_fine (k : PK) : (forged fine).take 48 = take 48 fine :=
  let ⟨_, hx⟩ := point_fine hf k []; (head_point tb hx).trans (congrArg (take 48) (hf _))
theorem ending_fine (N : Notion G) {s : State T} {p r g} (hp : s.description = some p) (hc : Hop.eval tb (check p r).run = some g) :
    Hop.eval tb (ending (new T N) ⟨r, [], [], forged fine, forged fine⟩ s) = true ↔
      ¬ N (under s.log g.gid) (format [] []) (· ∈ points (under s.log g.gid)) := by
  obtain ⟨x, hx⟩ := point_fine hf g.pk (format [] [])
  have e (l : List Bytes) : (fun x => (x, take 48 fine) ∈ Hop.eval tb (heads (fips (T := T)) l)) = (· ∈ l) :=
    funext fun x => propext ((mem_heads tb).trans ⟨(·.1), fun h => ⟨h, congrArg (take 48) (hf _).symm⟩⟩)
  have nz : take 48 fine ≠ zero := fine_ne
  simp only [eval_ending, hp, hc, Option.mem_def, Option.some.injEq, exists_eq_left', new, eval_new, hx, head_fine hf g.pk, e]
  simp [nz]
end
variable {ρ : Row} {W : World ρ.n}
def FlaggedAt (W : World ρ.n) (S : SignerSet (setting ρ W)) (j : Fin ρ.n) : Prop :=
  ∃ (l : Play (Call.Reply (T := Masked.signer ρ W))) (f : Forgery (Masked.setting ρ W)), ∃ cms sealed sd m s k u flags,
    Keyed l ∧ (∀ a ∈ S.1, Honest a → ∃ s' k' u', (made l)[s']? = some a ∧
      ⟨.request s' k' (.reveal u' S cms sealed f.ctx f.msg), some (sd a)⟩ ∈ l ∧
      if a = j then (s', k', u') = (s, k, u) else ∃ flags', ⟨.request s' k' (.sign u' sd), some flags'⟩ ∈ l ∧ flags' m = true) ∧
    (∀ s' k' u' sd' r, (made l)[s']? = some j → ⟨.request s' k' (.sign u' sd'), r⟩ ∉ l) ∧
    (∀ s' k' u' want r, ⟨.request s' k' (.answer u' want), r⟩ ∉ l) ∧ flags m = true ∧
    Judges _ l f Once false true ∧ Judges _ (l ++ [⟨.request s k (.sign u sd), some flags⟩]) f Never true false
theorem flagged_run (tb : (z : Ora (Masked.signer ρ W)) → z.Ans) (h : Rowed ρ) (htb : ∀ z, tb z ∈ (Ora.law z).support)
    (hf : ∀ y, tb (.f y) = fine) {y pre s} (h₀ : y ∈ (fixed (onGame tb) ((Repair.game (Masked.signer ρ W) .released).first ())).support)
    (go : Goes tb answer y.2 pre s) (keyed : Keyed pre) (dry : ∀ c ∈ pre, ∀ s k x, c.1 ≠ .request s k x)
    (hl : ∀ k, s.links k = ⟨none, none⟩) (log : s.log = []) (g : Group (setting ρ W)) {p r} (hp : s.description = some p)
    (hc : Hop.eval tb (check p r).run = some g)
    (hs : ∀ i ∉ W.C, ∃ n : ℕ, ∃ a : Held (setting ρ W), s.signers[n]? = some (g, a) ∧ (made pre)[n]? = some i ∧ a.i = i ∧
      Serves W a.rootKey ∧ Masked.ready i a.E (fun j => W.prf.use (if j = i then a.rootKey else a.pairKeys j) (.dither (tb (.s (.estimate g.sid))))) = true)
    (S : SignerSet (setting ρ W)) {i₁ j} (h1 : i₁ ∈ S.1) (o1 : i₁ ∉ W.C) (ne : i₁ ≠ j) (hj : j ∈ S.1) (oj : j ∉ W.C) :
    FlaggedAt W S j := by
  have : Nonempty (Held (setting ρ W)) := let ⟨_, a, _⟩ := hs _ oj; ⟨a⟩
  choose! ix a h₁ h₂ h₃ h₄ h₅ using hs
  have mj := mem_members.2 ⟨hj, oj⟩
  obtain ⟨l, L, u, sd, cms, sealed, ct, pts, k, run, q, last⟩ := short g (fun i => handOf tb (a i)) (fun x => tb (.s x))
    (fun i => (a i).toShare) (members S) (members_nodup S) S h.coins h.pos (fun _ _ => rfl) (fun i hi => by
      obtain ⟨m, hi⟩ := mem_members.1 hi
      refine ⟨h₃ i hi, m, ⟨hf, (h₄ i hi).nonce, (h₄ i hi).coins⟩, ?_⟩
      rw [M.restOf, noise_handOf, h₃ i hi]; exact ready_rest (h₅ i hi) m) mj
  have inj (i j) (hi : i ∉ W.C) (hj : j ∉ W.C) (e : ix i = ix j) : i = j :=
    Option.some.inj ((h₂ i hi).symm.trans (by rw [e]; exact h₂ j hj))
  have ok (m) (t : m ∈ l) : m.i ∉ W.C := (mem_members.1 (q.seats m t)).2
  have len : 2 * (l.length + 1) < 99 := by have := members_length S; have := h.small; have := q.length; omega
  obtain ⟨s₁, go₁, p₁, log₁⟩ := goes_logged tb (h₄ _ oj).wide a ix (· ∉ W.C) inj run ok s h₁ (fun _ _ => hl _)
    (by rw [log, List.length_nil]; omega)
  let z : Move (Fin ρ.n) (Note (setting ρ W)) (Masked.Req.Rep (ρ := ρ) (W := W)) :=
    ⟨j, .sign (u j) sd, some fun _ => true, [.answer ct (pts j)]⟩
  obtain ⟨s₂, go₂, p₂, log₂⟩ := goes_logged tb (h₄ _ oj).wide a ix (· ∉ W.C) inj (run.append (.cons last (by simp) (.nil _)))
    (fun m t => (List.mem_append.1 t).elim (ok m) fun t => List.mem_singleton.1 t ▸ oj) s h₁ (fun _ _ => hl _)
    (by rw [log, List.length_nil, List.length_append, List.length_singleton]; omega)
  have mem {x} (t : x ∈ l) : request ix x ∈ pre ++ l.map (request ix) := List.mem_append_right _ (List.mem_map_of_mem t)
  have from' {s k x r} (t : (⟨.request s k x, r⟩ : (x : Call (Masked.signer ρ W)) × x.Reply) ∈ pre ++ l.map (request ix)) :
      ∃ m ∈ l, ix m.i = s ∧ m.x = x := by
    obtain ⟨m, hm, e⟩ := List.mem_map.1 ((List.mem_append.1 t).resolve_left fun t => dry _ t s k x rfl)
    have := congrArg Sigma.fst e
    simp only [request, Call.request.injEq] at this
    exact ⟨m, hm, this.1, this.2.2⟩
  have put {m} (t : m ∈ l ++ [z]) (o : m.i ∉ W.C) {n} (hn : n ∈ m.n) : (m.i, n) ∈ under s₂.log g.gid :=
    mem_under.2 ((log₂ _).2 (.inr ⟨m, t, n, hn, by rw [h₃ _ o]⟩))
  refine ⟨pre ++ l.map (request ix), ⟨r, [], [], forged fine, forged fine⟩, cms, sealed, sd, ⟨0, h.pos⟩, ix j, 0, u j, fun _ => true,
    ?_, fun i hi oi => ⟨ix i, 0, u i, by rw [made_requests]; exact h₂ i oi, mem (q.reveal i (mem_members.2 ⟨hi, oi⟩)), ?_⟩,
    fun s' k' u' sd' r' e t => ?_, fun s' k' u' want r' t => ?_, rfl,
    judges_of tb htb h₀ (go.append go₁) (Bool.eq_false_iff.2 fun t => (ending_fine hf _ (p₁.trans hp) hc).1 t ?_)
      ((ending_fine hf _ (p₁.trans hp) hc).2 ?_), ?_⟩
  · obtain ⟨r, k⟩ := keyed
    refine ⟨r, fun i hi => ?_⟩
    obtain ⟨⟨m, rp, k₁, k₂⟩, k₃⟩ := k i hi
    exact ⟨⟨m, rp, by rw [started_requests]; exact k₁, List.mem_append_left _ k₂⟩, List.mem_append_left _ k₃⟩
  · split_ifs with e
    · rw [e]
    · exact ⟨_, mem (q.sign i (mem_members.2 ⟨hi, oi⟩) e), rfl⟩
  · obtain ⟨m, hm, rfl, x⟩ := from' t
    rw [made_requests, h₂ _ (ok m hm)] at e
    exact (q.unsigned m hm (Option.some.inj e)).1 _ _ x
  · obtain ⟨m, hm, -, x⟩ := from' t
    exact q.unanswered m hm _ _ x
  · have put {m} (t : m ∈ l) {n} (hn : n ∈ m.n) : (m.i, n) ∈ under s₁.log g.gid :=
      mem_under.2 ((log₁ _).2 (.inr ⟨m, t, n, hn, by rw [h₃ _ (ok m t)]⟩))
    have mi := mem_members.2 ⟨h1, o1⟩
    obtain ⟨x, hx⟩ := q.points i₁ mi ⟨0, h.pos⟩
    have t := put (q.sign i₁ mi ne) (List.mem_singleton_self _)
    exact ⟨S, ct, 0, ⟨j, put (q.reveal j mj) (List.mem_singleton_self _)⟩, i₁, h1, o1, _, x, t, hx, mem_points t hx⟩
  · have got {i n} (t : (i, n) ∈ under s₁.log g.gid) : ∃ m ∈ l, m.i = i ∧ n ∈ m.n := by
      obtain ⟨m, hm, n', hn, e⟩ := ((log₁ _).1 (mem_under.1 t)).resolve_left (by rw [log]; exact List.not_mem_nil)
      rw [h₃ _ (ok m hm)] at e; cases e; exact ⟨m, hm, rfl, hn⟩
    rintro ⟨S', ct', m', ⟨i, b⟩, all⟩
    obtain ⟨m, hm, -, hn⟩ := got b
    obtain rfl := q.bound m hm _ _ _ hn
    obtain ⟨pts', x, t, -⟩ := all j hj oj
    obtain ⟨m, hm, e, hn⟩ := got t
    exact (q.unsigned m hm e).2 _ _ hn
  · have e : pre ++ l.map (request ix) ++ [request ix z] = pre ++ (l ++ [z]).map (request ix) := by simp
    refine e ▸ judges_of tb htb h₀ (go.append go₂) ((ending_fine hf _ (p₂.trans hp) hc).2 id)
      (Bool.eq_false_iff.2 fun t => (ending_fine hf _ (p₂.trans hp) hc).1 t ⟨S, ct, 0,
        ⟨j, put (List.mem_append_left _ (q.reveal j mj)) oj (List.mem_singleton_self _)⟩, fun i hi oi => ?_⟩)
    have mi := mem_members.2 ⟨hi, oi⟩
    obtain ⟨x, hx⟩ := q.points i mi ⟨0, h.pos⟩
    have t : (i, .answer ct (pts i)) ∈ under s₂.log g.gid := by
      by_cases c : i = j
      · rw [c]; exact put (m := z) (List.mem_append_right _ (List.mem_singleton_self _)) oj (List.mem_singleton_self _)
      · exact put (List.mem_append_left _ (q.sign i mi c)) oi (List.mem_singleton_self _)
    exact ⟨_, x, t, hx, mem_points t hx⟩
export Rime.Estimates.Recorded (eval_ev)
omit [Caps] in
theorem dry_key {y : Rime.Live.Toy} (T : Signer y.G) : ∀ c ∈ keyPlay T, ∀ s k x, c.1 ≠ .request s k x := by
  intro c hc s k x
  simp only [keyPlay, play5, play4, play3, play2, play1, starts, steps, recovers, List.mem_append, List.mem_cons, List.mem_map] at hc
  rcases hc with ((((((rfl | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩) <;> exact nofun
theorem flagged_row (h : Good ρ) (hc : Coins ρ) (hK : 0 < ρ.K) (ht : ρ.t ≤ 9) {C : Finset (Fin ρ.n)} {i₀ : Fin ρ.n} (few : #C < ρ.t)
    (S : SignerSet (setting ρ (rowW ρ C i₀ fun _ => 0))) {i j} (hi : i ∈ S.1) (oi : i ∉ C) (ne : i ≠ j) (hj : j ∈ S.1) (oj : j ∉ C) :
    FlaggedAt (rowW ρ C i₀ fun _ => 0) S j := by
  let y := rowToy ρ C i₀ (rowF ρ fun _ => 0)
  let T := Masked.signer ρ (rowW ρ C i₀ fun _ => 0)
  refine flagged_run (toyTable T sess0 fun _ => fine) (rowed h hc hK ht) (toyTable_support T _ _ (sess_support _)) (fun _ => rfl)
    (first_mem (y := y) .released) (goes_key (y := y) (h.fit ..) fun i _ => passes h _ rfl i) ⟨_, keyed_key (y := y) (T := T)⟩ (dry_key (y := y) T)
    (fun _ => rfl) rfl (group0 y) (p := p0 y) (r := rec0 y) rfl ((eval_ev _ (noDraw_check ..)).trans (val_check (y := y)))
    (fun i m => ?_) S hi oi ne hj oj
  have e := key_signers (y := y) (T := T) i m
  exact ⟨_, held0 y i, e.1, e.2.1, rfl, serves h few _, ready_row h i fun j => if j = i then (held0 y i).rootKey else (held0 y i).pairKeys j⟩
theorem flagged : Flagged := fun z hz => by
  have hz : row.t = z.1 ∧ row.n = z.2.1 ∧ z.2.2 < row.t ∧ z.2.2 + 2 ≤ row.n ∧ 2 ≤ row.t ∧ row.t ≤ row.n := by revert z; decide
  obtain ⟨t, n, l, two, low, seats⟩ := hz
  obtain ⟨C, -, e⟩ := exists_subset_card_eq (s := (univ : Finset (Fin row.n))) (n := z.2.2) (by simp; omega)
  obtain ⟨i, hi, j, hj, ne⟩ := one_lt_card.1 (show 1 < #Cᶜ by rw [card_compl, Fintype.card_fin]; omega)
  obtain ⟨S, sub, -, c⟩ := exists_subsuperset_card_eq (subset_univ {i, j}) (n := row.t) (by rw [card_pair ne]; exact low)
    (by simpa using seats)
  rw [mem_compl] at hi hj
  exact ⟨row, row_mem, t, n, row_hinted, rowW row C i fun _ => 0, ⟨e, l, hi, toyScheme_binds⟩, toyKem_sound _ _ _ _, ⟨S, c⟩,
    i, sub (by simp), j, sub (by simp), ne, hi, hj,
    flagged_row row_good row_coins (by decide) (by decide) (e ▸ l) ⟨S, c⟩ (sub (by simp)) hi ne (sub (by simp)) hj⟩
end Rime.Estimates.Repair.Recorded
