import MoulinMajority.Proof.LinkFindEmptyWalk
import MoulinMajority.Proof.LinkFindEmptyWp
noncomputable section
namespace MoulinMajority.ByteBlame.Road.Empty
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.Linking MoulinMajority.Linking.Keep MoulinMajority.Linking.Mch MoulinMajority.ByteBlame.Finding
open Moulin.Engine (nth)
variable {G : Setup} {k : Kit G} {g : Fix'} {N : ℕ} {z z' : St G} {l : Link G} {t : Task G} {h : RoundLog G} {i j : Party G} {ω : Ledger G}
  {E : Party G → ℕ}

theorem next_facts (y : Flown G) : (y.next g).task = y.1.task ∧ (y.1.n ≠ 0 → (y.next g).sid = y.1.sid) ∧ (y.1.n ≠ 1 → (y.next g).ditherSalt = y.1.ditherSalt) ∧
    (y.1.n = 1 → (y.next g).ditherSalt = (cutOf y.1 y.2.2.1).word) :=
  ⟨rfl, fun n => if_neg n, fun n => if_neg fun e => n (Nat.succ.inj e), fun n => if_pos (congrArg (· + 1) n)⟩
theorem ofFn_getD {x : Bytes} (h : x.length = 64) : List.ofFn (fun n : Fin 64 => x.getD n 0) = x :=
  List.ext_getElem (by rw [h, List.length_ofFn]) fun i _ a => by rw [List.getElem_ofFn, List.getD_eq_getElem _ _ a]
theorem Led.back {l' H} (u : Led k g N l H E z ω) (n : 2 ≤ H.length) (t : l'.task = l.task) (r : l'.sid = l.sid) (nu : l'.ditherSalt = l.ditherSalt) : Led k g N l' H E z ω := by
  unfold Led at u ⊢
  rw [if_neg (show ¬ H.length ≤ 1 by omega)] at u ⊢
  obtain ⟨o, θ, a, b⟩ := u
  exact ⟨o, θ, a.congr t r rfl rfl fun _ => rfl, by simpa only [seedAt, t, r, nu] using b⟩
theorem note_nu {e I nu} (cur : ω.cur = some e) (lk : (z.2.2.firsts.lookup e).map (·.1) = some I) (po : Poised z.2.1.1 z.2.2.firsts e l.task I)
    (r : l.sid.length = 64) (hm : (h.map fun e => ({ e.1 with task := l.task }, e.2)) = h) :
    let ω' := noted g N z ω (.nu l h) nu; let o := ownAt z.2.1.1 (seen g (sh z.2)) l h (runOf' z.2.2.firsts I)
    (Guessed' g N z.2.2.firsts ((sh z.2).disclosed.map (·.1)) l h → ω'.guess) ∧ (Find.Few l.task ∧ Find.BadOf l.task (Find.totalsOf l.task o) → ω'.totals) ∧
      ω'.due = some (⟨l.task, (l.sid.getD · 0), fun i c => pick fun e => Finding.Low N e ∧ (cellAt g e "seed" (seedAt l h i c)).read 0 192 = (h.octets 0 i).getD c [],
        fun i c => both (after (2816 * c) (l.task.plan.additiveShare l.task i (o i)))⟩, nu, runOf' z.2.2.firsts I) := by
  have ok' : ∃ e' ∈ some e, ∃ J ∈ some I, Poised z.2.1.1 z.2.2.firsts e' l.task J ∧ l.sid.length = 64 := ⟨_, rfl, _, rfl, po, r⟩
  simp only [noted, Ledger.note, cur, Option.bind_some, lk, Option.elim_some, po.2.1, hm, Bool.or_eq_true, decide_eq_true_eq]
  exact ⟨.inr, fun q => .inr ⟨ok', q⟩, if_pos ok'⟩
end MoulinMajority.ByteBlame.Road.Empty
