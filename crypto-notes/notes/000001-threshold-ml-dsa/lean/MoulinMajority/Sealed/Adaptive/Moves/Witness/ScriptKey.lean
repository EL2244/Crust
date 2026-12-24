import MoulinMajority.Sealed.Adaptive.Moves.Witness.ScriptKeyEarly
import MoulinMajority.Sealed.Adaptive.Moves.Witness.ScriptKeyLate
import MoulinMajority.Sealed.Adaptive.Keys.Witness.Course
import MoulinMajority.Witness.OnBytes.RunScriptKey
/-! # The script of a key generation -/
noncomputable section
namespace MoulinMajority.Witness.KeyRuns
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.Linking MoulinMajority.Linking.Core
open Moulin.Proof.Box (Ora)
open MoulinMajority.ByteMove.Run.Script (fol_done)
open MoulinMajority.Sealed.Keys.Seen (firstStore key_data)
open Born
variable {G : Setup}

theorem Born.follows_any {α β : Type} {ok call} {p : PostCommit G α} {past live} (f : α → β) (h : Follows ok call Picks (fun _ _ => True) p past live) :
    Follows ok (fun _ => True) Picks (fun _ _ => True) (f <$> p) past live := by
  induction p generalizing past live with
  | ask x k ih => exact ⟨trivial, fun y u => ih y (h.2 y u)⟩
  | send s k ih => exact ⟨h.1, fun r l => ih r l (h.2 r l)⟩
  | done => trivial
  | fail => trivial
theorem Born.first_store (own : OutputShares) (l : List Ask) : firstStore own l = (stores l).head?.map fun x => (x.1, x.2 own) := by
  induction l with
  | nil => rfl
  | cons x l ih => cases x <;> first | exact ih | rfl
theorem Born.first_reply (t : Task G) (T δ r) (n : ℕ) : ((D t T δ r (n + 1)).reply 1).sid = (r 0).sid := by
  have : (L t T δ r (n + 1)).getD 0 {} = (V t T δ r 0).broadcast := by
    induction n with
    | zero => rfl
    | succ n ih => rw [L_succ, List.getD_append _ _ _ _ (by rw [L_length]; omega), ih]
  rw [Transcript.reply, D, List.reverse_reverse, this]; rfl
attribute [local irreducible] Plan.party Task.plan in
theorem key_script (hG : G.Ok) (hC : G.corrupt = ∅) (ne : (G.members 0).Nonempty) (g : Oracles) {s : Pair} (hs : InRange s) (hb : bits (G.params 0).row s = (true, true))
    (T₁ : Table G) : ∃ (T₀ : Table G) (key : KeyInfo) (c : ℕ → Vals), ((∀ i j n, T₀ i j (.opening n) = T₁ i j (.opening n)) ∧ ∃ δ, MoulinMajority.Sealed.Keys.Seen.Moves (.keygen 0) δ T₁ T₀) ∧ key.committee = 0 ∧ Common.image (g (Ora.a key.rho)) s = key.t ∧ c 0 = keyAndGram (G.params 0).row s ∧
      ∀ T, Alike T₀ T → ∃ B κ p own A q, Script (.keygen 0) T B 0 g 0 key (fun j => curve (G.f 0) c (G.point j)) κ p own A q (fun _ => 4) 4 := by
  have ok : (Task.keygen 0 : Task G).Ok := ⟨subset_rfl, ne, ((hG.2 0).2.2.resolve_left ne.ne_empty).2.1, trivial⟩
  obtain ⟨T₀, δ, r, N, κ, key, u, c, near, long, -, calm, rest, sid, fin, out, -, late, home, img, zero, last⟩ := key_data hG hC (.keygen 0) rfl ok g hs hb T₁
  generalize ht : (Task.keygen 0 : Task G) = t at *
  have k : Kind t := ht.symm
  have pa : passAt t = 23 := by rw [← ht]; rfl
  obtain ⟨j₀, m₀⟩ := ok.2.1
  have len (n) : ((L t T₀ δ r n).map fun r => (r, r.list)).length = n := by rw [List.length_map, L_length]
  obtain rfl : N = 23 := by
    have a := done_at k (fin _ m₀); rw [len] at a
    obtain ⟨m, f, e, -⟩ := calm.fly (N - 1) (by omega) j₀ m₀
    have b := (tight_at k m₀ e ⟨0, 0, 0⟩).1; rw [len] at b; omega
  have aud (n) : (V t T₀ δ r n).broadcast.audited = ∅ ∨ n = 0 := by
    by_cases e : n = 0
    exacts [.inr e, .inl (by simp only [V, honest, formReply, rest n e])]
  set q₀ := keyQ t (D t T₀ δ r 23) with hq
  have e₀ (j) : q₀ j = (fun _ => none) <$> keygenFinish t j 0 0 0 := by rw [hq, keyQ, first_reply, sid]
  have tidy (j) (hj : j ∈ t.parties) : Tidy (u j) := by
    obtain ⟨_, _, -, v, -⟩ := fol_done (member_shape ok (mem_union_left _ hj)) (fin j hj)
    have part (x : Output) (a : x ≠ .pad) : u j x = κ.out j (own' t T₀ δ j) x := by rw [(out j hj).1, Pi.add_apply, Pi.single_eq_of_ne a, add_zero]
    exact ⟨by rw [part .seedCoin nofun]; exact (v _).1, by rw [part .checkCoin nofun]; exact (v _).2⟩
  have w (j) (hj : j ∈ t.parties) : Wk t.parties (Tight t j (u j)) 4 (fun _ _ => True) (q₀ j) 0 := by
    rw [e₀]; subst ht; exact wk_keying hj (van_of_cut (tidy j hj).1) (out j hj).2 _
  have none' (j) (hj : j ∈ t.parties) (n) (lt : n < 4) : stores (lateAt g t t.parties u q₀ n j).1 = [] := (walk_at late hj (w j hj) n (by omega)).2.resolve_right fun c => by omega
  have st (j) (hj : j ∈ t.parties) : ∃ sh, stores (lateAt g t t.parties u q₀ 4 j).1 = [(key, sh)] ∧ sh (u j) = curve (G.f 0) c (G.point j) := by
    have e := last j hj
    rw [first_store] at e
    rcases (walk_at late hj (w j hj) 4 (by omega)).2 with v | ⟨-, ⟨k', sh⟩, v⟩ <;> rw [v] at e
    · cases e
    · have e := Option.some.inj e
      exact ⟨sh, by rw [v, show k' = key from congrArg Prod.fst e], (congrArg Prod.snd e).trans (by rw [← ht]; rfl)⟩
  refine ⟨T₀, key, c, ⟨near.1, δ, near.2⟩, home.trans (by rw [← ht]; rfl), img, zero.trans (by rw [← ht]; rfl), fun T al => ?_⟩
  let B (n : ℕ) : Party G → Message G := if n < 23 then earlyB t T₀ δ r n else lateB g t u q₀ (n - 23)
  have bl (n) : B (23 + n) = lateB g t u q₀ n := (if_neg (by omega)).trans (by rw [Nat.add_sub_cancel_left])
  refine ⟨B, fun _ => κ, fun n j => Witness.after t j (L t T₀ δ r n), u, fun n j => (lateAt g t t.parties u q₀ n j).1, lq g t t.parties u q₀, fun j => PartySteps.after_nil _,
    fun j hj => pa ▸ fin j (k.act ▸ hj), fun n lt j hj => early_of hG k ok al calm aud (fun _ v => if_pos v) n (pa ▸ lt) j (k.act ▸ hj), fun j hj m a e => ⟨q₀ j, ?_, rfl, fun past l => ?_⟩,
    fun j hj => tidy j (k.act ▸ hj), fun j hj n le => ?_, fun j hj n le => ?_, fun j hj _ => ?_, fun n name x m j hj i hi => ?_⟩
  · rw [k.act] at hj
    have := out_eq hG k ok al (B := B) (if_pos (by decide)) hj (fin j hj)
    rw [← e, ← (out j hj).1] at this
    rw [e₀, ← this]; subst ht
    unfold MoulinMajority.Sealed.OnBytes.Moves.entered
    rw [show MoulinMajority.Sealed.OnBytes.Moves.code 0 = 0 by decide +kernel, Pi.single_zero]
    simp only [add_zero]
  · rw [e₀]; subst ht; exact follows_any _ (keying_shape l 0 0 0)
  · obtain ⟨m, f, e, b, v⟩ := late_of k late w (show n < 5 by omega) (k.act ▸ hj)
    rw [pa]; dsimp only; rw [bl]
    exact ⟨m, f, e, b, fun _ => v⟩
  · rw [k.act] at hj
    split_ifs with e
    exacts [e ▸ st j hj, none' j hj n (by omega)]
  · rw [k.act] at hj
    obtain ⟨sh, e, -⟩ := st j hj
    have := tail_at late hj (e₀ j ▸ next_keying t j 0) 4 (by omega) (none' j hj)
    rwa [if_neg (by rw [e]; nofun)] at this
  · obtain rfl := batched_at k m
    obtain ⟨m', f, -, b, ⟨-, v⟩, -⟩ := tight_late late hj (w j hj) (show 2 < 5 by omega)
    rw [show B 25 = _ from bl 2, b]
    split_ifs at v
    · obtain ⟨name', x', e, -, v⟩ := v
      rw [show at' t 25 = _ from e, List.mem_singleton] at m
      cases m; exact v i hi
    · exact (v.2 rfl).elim
end MoulinMajority.Witness.KeyRuns
