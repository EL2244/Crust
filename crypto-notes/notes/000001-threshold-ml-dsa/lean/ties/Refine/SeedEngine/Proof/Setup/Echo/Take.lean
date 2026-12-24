import Refine.SeedEngine.Proof.Setup.Echo.Sort
/-! # The set-up: the pads come off -/
noncomputable section
namespace Refine.SeedEngine.Proof.Setup
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open Common (Bytes)
open Refine.Mldsa (Gives Took read)
variable {s : setup.Setup} {h : Holder} {u : Entry}
namespace Echo

/-- Piece i of the bytes from place a on, with the pad taken off. -/
def piece (f : Tape) (b : Bytes) (a i : ℕ) : Bytes := xorBytes (read f (32 * i) 32) ((b.drop (a + 32 * i)).take 32)
theorem take_spec (H : Is s h) (b : Slice U8) (fr : alloc.vec.Vec (alloc.vec.Vec Usize)) (j a e : Usize) (st : mldsa.keccak.Stream)
    {f : Tape} {L : List Entry} (hj : j.val < fr.val.length)
    (hL : (nats fr.val[j.val].val).map ((heldBy h.terms h.me)[·]?) = L.map some) (nd : L.Nodup) (G : Gives st f 0)
    (hb : a.val + 32 * L.length ≤ b.val.length) (he : e.val = L.length) :
    setup.Setup.echo_loop1_loop0 ⟨0#usize, e⟩ s b fr a j st ⦃ s' a' => a'.val = a.val + 32 * L.length ∧
      Is s' { h with key := fun u => if u ∈ L then piece f (bytes b.val) a.val (L.idxOf u) else h.key u } ⦄ := by
  have bl : b.val.length ≤ Usize.max := b.property
  have vl : fr.val[j.val].val.length = L.length := by simpa using congrArg List.length hL
  unfold setup.Setup.echo_loop1_loop0
  refine index_loop _ (fun k x => x.2.1.val = a.val + 32 * k ∧ Gives x.2.2 f (32 * k) ∧
    Is x.1 { h with key := fun u => if u ∈ L.take k then piece f (bytes b.val) a.val (L.idxOf u) else h.key u }) _ _ _ _
    (by simp) ⟨by simp, by simpa using G, by simpa using H⟩ ?_ ?_
  · rintro i it it' ⟨s', a', st'⟩ hi e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have hi : i.val < L.length := by omega
    simp only [setup.Setup.echo_loop1_loop0.body, e, bind_tc_ok]
    step as ⟨a1, ha1⟩
    step as ⟨x, hx, hx'⟩
    step with hidden_spec x st' (by rw [show x.val.length = x.length from rfl, hx']; omega) h2 as ⟨y, st2, hy, g2⟩
    step as ⟨v, hv⟩
    subst hv
    step as ⟨p, hp⟩
    have hu : (heldBy h.terms h.me)[p.val]? = some L[i.val] := by
      have := congrArg (·[i.val]?) hL
      simpa [nats, hp, hi, vl] using this
    step with key_spec h3 p hu as ⟨z, back, _, _, hz⟩
    step as ⟨a2, ha2⟩
    refine ⟨(_, _, _), rfl, by dsimp only; omega, by simpa [Nat.mul_add] using g2, ?_⟩
    refine (hz y).congr (fun _ _ => rfl) (fun u _ => ?_) fun _ _ => rfl
    dsimp only
    rw [List.take_succ_eq_append_getElem hi]
    by_cases c : u = L[i.val]
    · subst c
      rw [Function.update_self, if_pos (List.mem_append_right _ (List.mem_singleton_self _)), nd.idxOf_getElem, piece, hy, hx, List.slice, ← h1, bytes_take, bytes_drop]
      congr 2; omega
    · rw [Function.update_of_ne c]
      simp only [List.mem_append, List.mem_singleton, c, or_false]
  · rintro it it' ⟨s', a', st'⟩ e ⟨h1, -, h3⟩
    simp only [setup.Setup.echo_loop1_loop0.body, e, bind_tc_ok]
    rw [he] at h1 h3
    rw [List.take_length] at h3
    exact (spec_ok _).2 ⟨_, rfl, h1, h3⟩

/-- Bytes of the part from i. -/
def due (h : Holder) (i : ℕ) : ℕ := 32 * (sends h.terms i h.me).length
/-- The key that the reply b gives. -/
def opened (h : Holder) (b : Bytes) (u : Entry) : Bytes :=
  ((padded (h.tape (maker h.n u.set) "seed-engine/setup-send" (le 1 (maker h.n u.set) ++ le 1 h.me))
    (part h.me (due h) b (maker h.n u.set))).drop (32 * (sends h.terms (maker h.n u.set) h.me).idxOf u)).take 32
/-- The keys once the parts of the senders below k are read. -/
def upTo (h : Holder) (b : Bytes) (k : ℕ) (u : Entry) : Bytes :=
  if u ∈ sends h.terms (maker h.n u.set) h.me ∧ maker h.n u.set < k then opened h b u else h.key u

theorem open_spec (H : Is s h) (b : Slice U8) (hb : b.val.length = total h.n h.me (due h)) (fr : alloc.vec.Vec (alloc.vec.Vec Usize))
    {tot} (S : Sorted h (heldBy h.terms h.me).length fr tot) (n me : Usize) (hn : n.val = h.n) (hm : me.val = h.me) :
    setup.Setup.echo_loop1 ⟨0#usize, n⟩ s b me fr 0#usize ⦃ s' =>
      Is s' { h with key := fun u => if u ∈ sends h.terms (maker h.n u.set) h.me then opened h (bytes b.val) u else h.key u } ⦄ := by
  obtain ⟨f1, f2, -, -⟩ := S
  have V := H.keys.good
  unfold setup.Setup.echo_loop1
  refine index_loop _ (fun k x => x.2.val = total k h.me (due h) ∧ Is x.1 { h with key := upTo h (bytes b.val) k }) _ _ _ _
    (by simp) ⟨by simp, H.congr (fun _ _ => rfl) (fun u _ => by simp [upTo]) fun _ _ => rfl⟩ ?_ ?_
  · rintro j it it' ⟨s', a⟩ hj e ⟨h1, h2⟩
    dsimp only at h1 h2
    simp only [setup.Setup.echo_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    split
    · rename_i c
      have c : j.val ≠ h.me := by rw [← hm]; simpa [UScalar.eq_equiv] using c
      have hj : j.val < h.n := by omega
      have tp : total j.val h.me (due h) + due h j.val ≤ total h.n h.me (due h) := total_part hj c
      step with pads_spec h2 j me hj c (.inr ⟨rfl, hm⟩) as ⟨st, G⟩
      step as ⟨v, hv⟩
      have hL := f2 j.val (by omega)
      rw [got_all] at hL
      step with take_spec h2 b fr j a v.len st (by omega) hL (sends_nodup H.keys.good ..) G (by rw [due] at tp; omega)
        (by simpa [hv] using congrArg List.length hL) as ⟨s2, a2, g1, g2⟩
      refine ⟨(_, _), rfl, by dsimp only; rw [g1, h1, total_succ, if_neg c]; rfl, ?_⟩
      refine g2.congr (fun _ _ => rfl) (fun u _ => ?_) fun _ _ => rfl
      dsimp only [upTo]
      by_cases d : u ∈ sends h.terms j.val h.me
      · have mk : maker h.n u.set = j.val := (mem_sends.1 d).2.2.1
        have lt := List.idxOf_lt_length_of_mem d
        have pl : (part h.me (due h) (bytes b.val) j.val).length = due h j.val := part_length (by simpa using hb) hj c
        rw [if_pos d, if_pos ⟨mk ▸ d, by omega⟩, opened, mk, padded_piece _ _ _ _ (by rw [pl, due]; omega), hm, h1, part, piece,
          List.drop_take, List.take_take, List.drop_drop, min_eq_left (by rw [due]; omega)]
        rfl
      · rw [if_neg d]
        by_cases mk : maker h.n u.set = j.val
        · rw [mk, if_neg fun c => d c.1, if_neg fun c => d c.1]
        · have : maker h.n u.set < j.val + 1 ↔ maker h.n u.set < j.val := by omega
          simp only [this]
    · rename_i c
      have c : j.val = h.me := by rw [← hm]; simpa [UScalar.eq_equiv] using c
      refine (spec_ok _).2 ⟨_, rfl, by dsimp only; rw [h1, total_succ, if_pos c]; rfl, ?_⟩
      refine h2.congr (fun _ _ => rfl) (fun u _ => ?_) fun _ _ => rfl
      dsimp only [upTo]
      by_cases d : u ∈ sends h.terms (maker h.n u.set) h.me
      · have := (mem_sends.1 d).2.2.2.1
        have : maker h.n u.set < j.val + 1 ↔ maker h.n u.set < j.val := by omega
        simp only [this]
      · simp only [d, false_and]
  · rintro it it' ⟨s', a⟩ e ⟨-, h2⟩
    simp only [setup.Setup.echo_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h2.congr (fun _ _ => rfl) (fun u hu => ?_) fun _ _ => rfl⟩
    have := (makers_hold V (mem_heldBy.1 hu).1).1
    dsimp only [upTo]
    simp only [show maker h.n u.set < n.val by rw [hn]; exact this, and_true]

end Echo
end Refine.SeedEngine.Proof.Setup
