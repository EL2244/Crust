import MoulinMajority.WithoutKeyFile.Approvals.Proof.Inv
noncomputable section
namespace MoulinMajority.WithoutKeyFile.Approvals.Exact
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.Byte
variable {G : Setup} {k : Kit G} {o : Oracles} {h : Bytes → Dig} {d : Hosts G} {z : St G} {f : ℕ → ℕ}

theorem short_inj {p p' : List Bytes} (u : Short p) (u' : Short p') (e : encode p = encode p') : p = p' := by
  induction p generalizing p' with
  | nil => cases p' with
    | nil => rfl
    | cons a l => exact (encode_ne_nil a l e.symm).elim
  | cons a l ih => cases p' with
    | nil => exact (encode_ne_nil a l e).elim
    | cons a' l' =>
      obtain ⟨v, w⟩ := encode_head (u a List.mem_cons_self) (u' a' List.mem_cons_self) e
      rw [v, ih (fun x m => u x (List.mem_cons_of_mem _ m)) (fun x m => u' x (List.mem_cons_of_mem _ m)) w]
theorem pieces_short (n : ℕ) (c : Bytes) : ∀ p ∈ pieces (.replicate n 64) c, p.length < 2 ^ 100 := by
  induction n generalizing c with
  | zero => nofun
  | succ n ih => exact List.forall_mem_cons.2 ⟨(List.length_take_le ..).trans_lt (by norm_num), ih _⟩
theorem sid_reply {D : Transcript G} (n : D.past ≠ []) : D.sid =
    some (D.task, fun j => if j ∈ D.task.parties ∪ D.task.receivers then some ((D.reply 1).nonces j) else none, sid D) := by
  rw [Transcript.sid, sid, Transcript.reply, List.getD_eq_getElem?_getD, Nat.sub_self, ← List.head?_eq_getElem?, List.head?_reverse,
    List.getLast?_eq_some_getLast n]; rfl
theorem sid_later {D D' : Transcript G} (e : D'.task = D.task) (v : D.past <:+ D'.past) (n : D.past ≠ []) : D'.sid = D.sid := by
  rw [sid_reply n, sid_reply fun c => n (List.suffix_nil.1 (c ▸ v)), e, sid, sid, later_reply v one_pos (List.length_pos_iff.2 n)]
theorem pub_one (g : Good k o h d z) (w : WireFacts o h z) {j key key'} (a : (j, key) ∈ pubs z.2) (a' : (j, key') ∈ pubs z.2) : key = key' := by
  have e : d.disk.map (·.1) = (pubs z.2).map (·.1) := by
    have := (g.disk.imp fun _ _ => And.left)
    rwa [← List.forall₂_map_left_iff (R := fun a (p : _ × KeyInfo) => a = p.1), ← List.forall₂_map_right_iff (R := Eq) (f := Prod.fst),
      List.forall₂_eq_eq_eq] at this
  have n : ((pubs z.2).map (·.1)).Nodup := e ▸ List.pairwise_map.2 (g.apart.imp_of_mem fun m m' u v => u (g.seat w m m' v ▸ ⟨rfl, rfl⟩))
  exact (Prod.mk.inj (List.inj_on_of_nodup_map n a a' rfl)).2
def Backs (z : GameState G) : Prop := ∀ a ∈ late z, a.2.task.attempts = 0 → Core.Backed (early z) a.2
/-- Two committed runs with one identifier are in one session of the game. -/
theorem same_session (m : Sharp h d z f) (g : Good k o h d z) (w : WireFacts o h z) (n : ¬ Clash h d.seen) (bk : Backs z.2) {v v'} (a : v ∈ late z.2)
    (a' : v' ∈ late z.2) (tz : v.2.task.attempts = 0) (tz' : v'.2.task.attempts = 0) (e : sid v.2 = sid v'.2) : v.2.sid = v'.2.sid := by
  have facts {v} (a : v ∈ late z.2) (tz : v.2.task.attempts = 0) : v.2.past ≠ [] ∧ Drawn h d z.1 v.2.task (v.2.reply 1) ∧
      ∀ j ∈ honest v.2.task, ∃ i, (v.2.reply 1).nonces j = .inl i := by
    have peer (j) (mj : j ∈ honest v.2.task) : v.2.past ≠ [] ∧ Drawn h d z.1 v.2.task (v.2.reply 1) ∧ ∃ i, (v.2.reply 1).nonces j = .inl i := by
      obtain ⟨b, mb, e₁, e₂, base, nb, s₁, s₂⟩ := bk v a tz j mj
      have e₃ : b.2.reply 1 = v.2.reply 1 := by rw [Core.reply_one nb s₁, Core.reply_one nb s₂]
      have pb : b.2.past ≠ [] := fun c => nb (List.suffix_nil.1 (c ▸ s₁))
      refine ⟨fun c => nb (List.suffix_nil.1 (c ▸ s₂)), e₂ ▸ e₃ ▸ m.first b mb (e₂ ▸ tz) pb, ?_⟩
      obtain ⟨x, mx, rfl⟩ := List.mem_map.1 mb
      obtain ⟨i, mi⟩ := List.mem_iff_getElem?.1 mx
      have := m.sane.own i x mi _ (sid_reply pb)
      exact ⟨i, by rw [← e₃, ← e₁]; exact Option.some.inj ((if_pos (by rw [e₂, show x.party = j from e₁]; exact (mem_sdiff.1 mj).1)).symm.trans this)⟩
    obtain ⟨x, mx, rfl⟩ := List.mem_map.1 a
    have := peer _ (m.sane.late x mx).2.2.1
    exact ⟨this.1, this.2.1, fun j mj => (peer j mj).2.2⟩
  obtain ⟨n₁, ⟨p, b, u₁, u₂, u₃, u₄, u₅⟩, own⟩ := facts a tz
  obtain ⟨n₂, ⟨p', b', v₁, v₂, v₃, v₄, v₅⟩, own'⟩ := facts a' tz'
  have E := short_inj u₃ v₃ (encode_head label_short label_short (same_input n u₁ v₁ (u₂.symm.trans ((congrArg List.ofFn e).trans v₂)))).2
  obtain ⟨j₀, t, past⟩ := v; obtain ⟨j₁, t', past'⟩ := v'
  dsimp only at *
  obtain ⟨rfl, rfl⟩ : t = t' ∧ p = p' := by
    cases t <;> cases t' <;> try first | exact u₄.elim | exact v₄.elim
    · obtain ⟨_, _, _, _, rfl, c⟩ := u₄; obtain ⟨_, _, _, _, rfl, c'⟩ := v₄
      have q := (List.append_inj E rfl).1
      cases q; exact ⟨by rw [g.roster_of w n c c'], rfl⟩
    · obtain ⟨_, _, _, _, rfl, -⟩ := u₄; obtain ⟨⟨_, _, _, _, _, _, _, rfl, -⟩, -⟩ := v₄; simp at E
    · obtain ⟨_, _, _, _, rfl, -⟩ := v₄; obtain ⟨⟨_, _, _, _, _, _, _, rfl, -⟩, -⟩ := u₄; simp at E
    · obtain ⟨⟨_, _, _, _, _, _, _, rfl, -, c⟩, F⟩ := u₄; obtain ⟨⟨_, _, _, _, _, _, _, rfl, -, c'⟩, F'⟩ := v₄
      have q := (List.append_inj E rfl).1
      cases q
      obtain ⟨x, mx, x₁, rfl, rfl⟩ := F _ _ _ rfl; obtain ⟨y, my, y₁, rfl, rfl⟩ := F' _ _ _ rfl
      exact ⟨by rw [g.roster_of w n c c', m.one x mx y my (x₁.trans y₁.symm)], rfl⟩
  have B (j) (mj : j ∈ t.parties ∪ t.receivers) : b j = b' j :=
    List.map_inj_left.1 (List.append_cancel_left E) j (by simpa [Task.partyList, Task.receiverList] using mj)
  rw [sid_reply n₁, sid_reply n₂, e]
  refine congrArg (fun x => some (t, x, _)) (funext fun j => ?_)
  split_ifs with mj
  swap; · rfl
  by_cases c : j ∈ G.corrupt
  · rcases q : ((⟨t, past⟩ : Transcript G).reply 1).nonces j with i | i
    · exact (((u₅ j).1 i q).1 c).elim
    rcases q' : ((⟨t, past'⟩ : Transcript G).reply 1).nonces j with i' | i'
    · exact (((v₅ j).1 i' q').1 c).elim
    rw [(u₅ j).2 i q, (v₅ j).2 i' q', B j mj]
  · obtain ⟨i, q⟩ := own j (mem_sdiff.2 ⟨mj, c⟩); obtain ⟨i', q'⟩ := own' j (mem_sdiff.2 ⟨mj, c⟩)
    obtain ⟨-, x, mx, rfl⟩ := (u₅ j).1 i q; obtain ⟨-, x', mx', rfl⟩ := (v₅ j).1 i' q'
    rw [B j mj] at mx
    rw [q, q', Option.some.inj (mx.symm.trans mx')]
/-- Shares of one session have one public part, and their runs heard the same bytes. -/
theorem same_key (hG : G.Ok) (sn : ByteMove.Tie.Sane z.2) {j j' D D' key key'} (a : Echoed z j D key) (a' : Echoed z j' D' key') (e : D.sid = D'.sid) :
    key = key' ∧ D.past.map (·.aux) = D'.past.map (·.aux) := by
  obtain ⟨I, hI, -, s⟩ := a.seals; obtain ⟨I', hI', -, s'⟩ := a'.seals
  obtain rfl : I = I' := Option.some.inj (hI.symm.trans (e.trans hI'))
  obtain ⟨t, r, r', past, rfl, rfl, l, w⟩ := ByteMove.Tie.stored_same hG sn a.stored a'.stored hI hI'
  obtain ⟨⟨_, q⟩, q₁⟩ := a.parsed r past rfl; obtain ⟨⟨_, q'⟩, q₁'⟩ := a'.parsed r' past rfl
  have bytes := ByteMove.Tie.last_bytes a.stored.ok l q q' w
  refine ⟨?_, by rw [List.map_cons, List.map_cons, q₁, q₁', bytes]⟩
  have list : r.list = r'.list := by
    obtain ⟨-, cs, p₁, p₂⟩ := q; obtain ⟨-, cs', p₁', p₂'⟩ := q'
    rw [← bytes, p₁] at p₁'; cases p₁'; exact p₂.trans p₂'.symm
  have all (n) : ((⟨t, r :: past⟩ : Transcript G).reply n).list = ((⟨t, r' :: past⟩ : Transcript G).reply n).list := by
    rcases Nat.lt_trichotomy (n - 1) past.length with c | c | c
    · rw [Wire.reply_old (D := ⟨t, past⟩) c, Wire.reply_old (D := ⟨t, past⟩) c]
    · rw [Wire.reply_new (D := ⟨t, past⟩) c, Wire.reply_new (D := ⟨t, past⟩) c, list]
    · simp only [Transcript.reply]; rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
  cases t with
  | keygen ρ =>
    obtain ⟨b₁, b₂⟩ := a.keyed ρ rfl; obtain ⟨c₁, c₂⟩ := a'.keyed ρ rfl
    rw [all] at b₁ b₂
    cases key; cases key'
    obtain rfl := s.1.trans s'.1.symm; obtain rfl := s.2.1.trans s'.2.1.symm; obtain rfl := s.2.2.trans s'.2.2.symm
    obtain rfl := b₁.trans c₁.symm; obtain rfl := b₂.trans c₂.symm; rfl
  | batch => exact s.elim
  | reshare => exact s.trans s'.symm
theorem seals_no {t : Task G} {no of key} (u : Seals t no of key) : key.runNo = no := by
  cases t
  exacts [u.1, u.elim, by rw [show key = _ from u]]
theorem Rode.up {D : Transcript G} {y} (u : Rode h d D (storesAt D.task) y) : (upTo D).sid = D.sid := by
  refine (sid_later (D := upTo D) (D' := D) rfl (List.drop_suffix ..) fun c => ?_).symm
  have := congrArg List.length c; have := u.1; have := u.2.1
  simp [upTo] at *; omega
theorem Sharp.entry (m : Sharp h d z f) {x} (a : x ∈ z.1.stored) : (x.1, x.2.2.1) ∈ pubs z.2 ∧ ∃ e ∈ d.disk, e.1 = x.1 ∧ e.2.name = x.2.1 := by
  refine ⟨m.same ▸ List.mem_map.2 ⟨x, a, rfl⟩, ?_⟩
  obtain ⟨i, u, rfl⟩ := List.getElem_of_mem a
  exact ⟨_, List.getElem_mem (m.lined.length_eq ▸ u), m.lined.get (m.lined.length_eq ▸ u) u⟩
end MoulinMajority.WithoutKeyFile.Approvals.Exact
