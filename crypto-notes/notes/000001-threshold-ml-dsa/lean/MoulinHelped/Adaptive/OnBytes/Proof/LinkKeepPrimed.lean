-- Counterpart under static corruption: `MoulinHelped.Proof.LinkKeepPrimed`.
import MoulinHelped.Adaptive.OnBytes.Proof.LinkKeepFront
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Keep
open Classical Finset Function Shared.Games Moulin.Proof Common
attribute [local instance] noBad
variable {G : Setup} {k : Kit G} {g : Fix'} {s s₀ : Wires G} {σ σ' : Mach G} {l : Link G} {x : Cut G} {c : ℕ} {common private' : Bytes}

def taken (l : Link G) (rid dg : Bytes) (keys runs : Party G → ℕ) (apart : List (Party G)) : Link G :=
  { l with sid := rid, n := l.n + 1, digest := dg, keys := keys, runs := runs, apart := apart }
def worded (l : Link G) (x : Cut G) (r : Broadcast G) (w : Option ℕ) (m : Option Bytes) (F : Finset (Party G)) : Link G :=
  { l with ditherSalt := if l.n = 2 then x.word else l.ditherSalt, audited := if l.n = 3 then r.audited else l.audited
           masked := if l.n = 19 ∧ l.attempts = 0 ∧ l.task.attempts ≠ 0 then decoded l.task r.list else l.masked
           rid := if l.n = 1 then (⟨l.task, [r]⟩ : Transcript G).sid else l.rid, wide := w, past := marked m r :: l.past, fallen := F }
theorem common_eq (l : Link G) (n : ℕ) : let a := if n = 3 ∧ l.task.attempts ≠ 0 then audits g (encode [l.sid, x.word]) else 0
    l.common x s₀ a common = commonAt g l.party l.task ⟨x.cs, []⟩ n l.sid common (l.common x s₀ a common).nonces := by
  have w : Cut.word ⟨x.cs, []⟩ = x.word := rfl
  intro a; unfold commonAt; rw [w]
  show _ = ({ Link.common _ _ _ a common with nonces := _ } : Broadcast G)
  clear_value a; rfl
theorem primed_of (ok : k.Ok) (B : Reading k g s₀ s σ c l x common private') (S : Still₀ k g s σ σ') {rid dg keys runs apart bad w m} (hm : Marks l m)
    (t2 : l.n = 0 → l.attempts = 0 → x.bytes l.party = l.nonce) (ck : l.n ≠ 0 → Checked σ' l x bad)
    (hr : if l.n = 0 then Hashed σ' "rid" (l.parts ++ (l.task.partyList ++ l.task.receiverList).map x.bytes) rid else rid = l.sid)
    (hd : let v := viewed (if l.n = 0 then rid else l.digest) common m; Hashed σ' v.1 v.2 dg)
    (k1 : l.n ≠ 0 → keys = l.keys ∧ runs = l.runs ∧ apart = l.apart)
    (k0 : l.n = 0 → Inherits s (taken l rid dg keys runs apart) ∧
      (∀ r : Broadcast G, (∀ j, r.nonces j = nonceOf x s₀ j) → Keys s σ' (taken l rid dg keys runs apart) r) ∧
      (∀ j ∈ others l, j ∈ fl σ' → KeysLost s σ' (taken l rid dg keys runs apart) j) ∧ ∀ j ∈ apart, j ∈ fl σ' ∨ l.task matches .keygen _)
    (kw : if l.n + 1 = 23 ∧ l.task matches .keygen _ then ∃ c, w = some c ∧ σ'.2.Unused c ∧ (∀ o ∈ origins s, c ∉ o.seeds) ∧
      (sh σ').namesOf[c]? = some (some (k.host l.party)) else w = l.wide) :
    let l₂ := taken l rid dg keys runs apart
    let r := l₂.common x s₀ (if l.n + 1 = 3 ∧ l.task.attempts ≠ 0 then audits g (encode [rid, x.word]) else 0) common
    Primed k g s (plus σ' (worded l₂ x r w m s₀.fallen) r) c l (worded l₂ x r w m s₀.fallen) (marked m r) ⟨fun _ => none, (worded l₂ x r w m s₀.fallen).received x, bad⟩ := by
  intro l₂ r
  have ml := List.mem_of_getElem? B.mem
  have mo (n : l.n = 0) : stat l ∈ origins s := B.origins ▸ (first_open B.before ml B.open' n).2.2.2.2.2
  have H := (B.before.2 l ml).here B.before.1 ml
  obtain ⟨cs, ps, -⟩ := cut_parts B.cut
  have T : Still k g s σ' (plus σ' (worded l₂ x r w m s₀.fallen) r) := still_plus S.inv
  have U := S.trans T.toStill₀
  have nn (j) := common_nonces (l := l₂) (x := x) (s₀ := s₀) (common := common)
    (a := if l.n + 1 = 3 ∧ l.task.attempts ≠ 0 then audits g (encode [rid, x.word]) else 0) j
  have m0 (n : l.n = 0) : m = none := hm.plain (first_open B.before ml B.open' n).2.1
  have one (n : l.n = 0) : Chain g s (plus σ' (worded l₂ x r w m s₀.fallen) r) l.task l.parts ((l.task.partyList ++ l.task.receiverList).map x.bytes) rid dg 1 0 0 [r] := by
    obtain ⟨-, z2, -⟩ := first_open B.before ml B.open' n; rw [(no_tag_first n z2).1] at cs
    rw [if_pos n] at hr hd; rw [m0 n] at hd
    have M := (S.inv.1.made _ (mo n)).1
    have er : r = commonAt g l.party l.task ⟨x.cs, []⟩ (0 + 1) rid common r.nonces := by rw [← n]; exact common_eq l₂ (l.n + 1)
    rw [show [r] = [_] from congrArg (· :: []) er]
    refine .view (m := none) l.party 0 0 x.cs common r.nonces (.base ⟨(List.length_map _).trans_le (all_length ok.1 M.ok), fun y my => ?_⟩ (hr.mono T.grows)
      ⟨M.ok, M.reads.mono T.grows⟩) cs ⟨nofun, hd.mono T.grows⟩
      ((if_pos rfl).mpr ⟨rfl, names_first (l := l₂) ok S.inv.1 B.origins M.ok (congrArg (· + 1) n) cs⟩) fun _ => by omega
    obtain ⟨j, mj, rfl⟩ := List.mem_map.1 my
    obtain ⟨b, e, u⟩ := (if_pos mj).mp (first_listed (j := j) cs); rw [Cut.bytes, e]; exact u
  refine ⟨T.inv, ⟨(B.before.2 l ml).mono B.before.1 (B.grows.trans U.grows) (fun _ _ _ => ⟨by unfold wd; rw [U.z], by rw [U.seconds]⟩)
    (fun _ _ => by unfold lt; rw [U.z]) (fun _ _ => by unfold lt; rw [U.z]) (fun _ _ _ => by rw [U.wides]) U.fl, B.open'⟩, B.slot, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, fun d hd' => ?_, fun n => (m0 n).symm ▸ ⟨⟨mo n, (k0 n).1,
      ?_, ⟨_, _, one n⟩, ?_⟩, fun y my e => ?_, fun j i e => ?_⟩, fun n => ?_, ⟨fun n => if_neg n, fun n u => ?_, fun n => (if_pos n).trans (marked_audited ..).symm⟩,
    ⟨common, private', x, bad, s₀, _, m, B.cut, ?_, rfl, rfl⟩, fun n => (k0 n).2.2, rfl, B.before.1.fell.wire.trans U.fl.symm, ?_, kw⟩
  · rcases hd' with ⟨n, e⟩ | ⟨-, ⟨n, sh⟩, nb, ch⟩
    · obtain ⟨z1, z2, z3, -⟩ := first_open B.before ml B.open' n
      have R := (B.before.2 l ml).2; rw [z1] at R
      exact ⟨rfl, ⟨Nat.le_add_left .., by show l.fast = kindOf _ _ l.attempts _; rw [R.2.1.1.2, z2]; rfl⟩, _, by rw [e, m0 n]; show Chain g s _ l.task l.parts _ rid dg (l.n + 1) l.attempts l.start [r]; rw [n, z2, z3]; exact one n⟩
    · rw [if_neg (by omega)] at hr hd; subst hr
      rw [show marked m r :: d.past = _ :: d.past from congrArg (marked m · :: d.past) (common_eq l₂ (l.n + 1))]
      have st := (chain_len ch).2
      exact ⟨rfl, ⟨Nat.le_add_left .., sh.trans (by
          show _ = kindOf _ (l.n + 1) l.attempts l.start
          unfold kindOf; rw [show l.n + 1 - l.start = l.n - l.start + 1 by omega, List.getD_cons_succ])⟩,
        nb, .view l.party l.live l.taken x.cs common r.nonces (ch.mono (.refl _ _)) (sh ▸ cs) ⟨fun p u => (hm p u).2, hd.mono T.grows⟩
        ((if_neg (by omega)).mpr (funext fun j => (nn j).trans (if_neg fun u => absurd (Nat.succ.inj u) (by omega)))) fun hk => by
          have R := (B.before.2 l ml).2
          rcases e : l.runBelow with e' | e' <;> rw [e] at R
          · obtain ⟨a, -, -, ps, -⟩ := R.2.2 B.open'; exact passAt_packed hk ▸ ps
          · obtain ⟨a, -, -, -, -, -, ps, -⟩ := R; exact absurd ps.2 hk⟩
  · exact (k0 n).2.1 r fun j => (nn j).trans (if_pos (congrArg (· + 1) n))
  · obtain ⟨-, z2, -⟩ := first_open B.before ml B.open' n
    refine (nn l.party).trans ((if_pos (congrArg (· + 1) n)).trans ?_)
    rw [nonceOf]
    rcases u : x.peerLink s₀ l.party with _ | b
    · simpa [t2 n z2] using List.find?_eq_none.1 u l ml
    · obtain ⟨m1, -, m3, -⟩ := mate_origin S.inv.1 B.origins u
      have := (S.inv.1.made _ m1).2 _ (mo n); split_ifs at this with f
      exacts [congrArg _ f, (this.1 (m3.trans (t2 n z2))).elim]
  · have := (B.before.1.firsts.1 y (U.firsts ▸ my)).2.1
    exact (first_open B.before ml B.open' n).2.2.2.2.1 (show Replied s₀ (worded l₂ x r w m s₀.fallen).first from e ▸ this)
  · rw [marked_nonces, nn j, nonceOf] at e; split_ifs at e
    rcases u : x.peerLink s₀ j with _ | b <;> rw [u] at e <;> cases e
    exact T.inv.1.first_lt (o := stat (back b)) (mate_origin S.inv.1 B.origins u).1
  · obtain ⟨a, b, c⟩ := k1 (by omega); rw [if_neg (by omega)] at hr; exact ⟨hr, a, b, c⟩
  · have n1 : l.n = 1 := Nat.succ.inj n
    have R := (B.before.2 l ml).2
    show (if l₂.n = 2 then x.word else l₂.ditherSalt) ≠ []
    rw [if_pos (show l₂.n = 2 from n)]
    rcases e : l.runBelow with e' | e' <;> rw [e] at R
    · obtain ⟨a, -, W, -⟩ := R.2.2 B.open'
      rw [Link.fields, if_pos W.2.2.2.1, n1] at cs
      have M := (B.before.1.made _ (mem_origins ml R.2.1.2)).1
      refine word_second cs fun t0 => u (List.length_eq_zero_iff.1 (M.seeds.2.2.trans ?_))
      rw [show (stat l).task.candidates = 0 by show l.task.candidates = 0; rw [Task.cands_plain (Task.plain_of_tries H.1 t0), t0]]; split_ifs <;> rfl
    · obtain ⟨a, -, -, -, -, -, ⟨ps, -⟩, -⟩ := R; have := three_le l.task; omega
  · rcases Nat.eq_zero_or_pos l.n with n | n
    · intro z mz t
      obtain ⟨f, mf, u⟩ := List.mem_flatMap.1 (ps ▸ List.mem_map_of_mem mz : z.1 ∈ _)
      obtain ⟨_, -, e⟩ := List.mem_map.1 u
      rw [← e, (no_tag_first n (first_open B.before ml B.open' n).2.1).2 f mf] at t; cases t
    · exact ck (by omega)
  · show (if l.n + 1 = 1 then _ else _) = if l.n = 0 then _ else _
    by_cases n : l.n = 0
    · simp only [n, if_true, zero_add]; cases m <;> rfl
    · rw [if_neg (by omega), if_neg n]; rfl
end MoulinHelped.Adaptive.OnBytes.Linking.Keep
