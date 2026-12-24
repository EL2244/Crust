# Gyre on an untrusted log: lines make progress

Here we prove Theorem 5 of [the proof for Gyre on an untrusted log](gyre-async.md#2-the-claims). A line of sessions reaches its CERT or its next SIG within the bounds given in section 2, on a true chain if the line is not barred, and under an honest sequencer if the sequencer keeps it. All queries are classical. Every claim holds up to the first miss and under the premises of section 1, which include finitely many restarts (N1).

Sections 2, 4 and 7 of [the rules](../specs/gyre-async.md) are assumed, as is [section 5 of that proof](gyre-async.md#5-progress). Labels like B4 and L5 refer to rules. A4 to A12 are sections of [the byte file](../specs/gyre-async-bytes.md), and Theorem 4 and Lemmas 11 to 22 are the ones in the proof.

## 1. Model and premises

Take Few, Exact, Arrive and [Q1 to Q4](../specs/gyre-async.md#premises-under-which-the-logs-serve). As in Theorem 4, local work ends and each identity signature comes within its cap on passes. The chain is true, and each of its final blocks passed an honest voter's test. The sequencer is honest. A *miss* is a [stop](gyre-async.md#31-stops), a resharing or key generation whose spares run out, a signing session with no live attempt, or a seed on which ExpandA runs out. Each claim holds up to the first miss, for classical queries.

**Terms.** The *level* of a line is $`\lfloor \kappa/g \rfloor`$, and its clock runs $`W`$ times 2 to the level (L5). A *quorum* is a set of $`T`$ good positions of a session's committee, each with one process that keeps running under one life. *Steady targets* are $`N' - a'`$ such positions of the target. A session is *full* if it lists the lives of a quorum, on a chain that of its line (N2). A full session is *served* if three things hold for the processes of its quorum and its steady targets until the log closes it or writes a SIG in it.

1. They approve the task, and members each MSG's message, once they have read it. They neither close nor erase the session. They get the output that it names, and each member then joins in its turn.

2. They read the same OPEN and entries, each within a fixed delay.

3. An entry of each kind and index that they keep submitting enters within a fixed delay. On a chain this covers each valid record, and under a sequencer each entry that their own objects, outputs or signatures make valid. Lemmas 3 and 5 give the delays.

A *trial* is a signing session that takes its MSG 1. It lies *after* a tick if it takes MSG 1 after the step of box L at this tick, and it *fails* if END closes it before any miss while MSG 1 lacks its SIG. The *past* at a time is the adversary's view with the logs, clocks and approvals so far, and the time of the first miss if one has come. A sequencer's log holds its requests, pings and lists. The past holds no hidden value of a session. The past at a tick is that at the step of box L there, on a chain when this block becomes final, and a tick that depends on the run *reads only the past* if the past at each tick tells whether this is the tick meant. A block is *proposed* when its leader reads what it keeps, which is after its parent was proposed. A *steady voter* of an epoch is an honest voter with one node, which runs from the epoch's first block, or from its last start, until the epoch ends. A *steady block* is a final block of such a voter.

**Premises.** N1 to N6 fix how Q1 to Q4 are read. Q3 states N3, and Q2 the bound on chance in N4. Q4 states N6 and the second sentence of N5, two duties beside the rules.

| | Words |
|-|-|
| N1, restarts | A *restart* is a start of a process of a good position other than its party's first, a new life under L6 at such a process, or a start of a steady voter's node after the first block of its epoch. Restarts are finite in number. |
| N2, chains | Fix a height $`h_0`$ such that the last restart came before block $`h_0`$ was proposed and Q1 and Q3 hold from then on. Each line that is not barred has one quorum and steady targets, which run from its start or from $`h_0`$ until it closes. Q3's three bounds are $`\lambda_1, \lambda_2, \lambda_3`$, with $`L \ge \lambda_1 + \lambda_2 + \lambda_3`$. From $`h_0`$ on, any $`\lambda_1`$ heights in a row hold a steady block $`S`$. Steady voters of its epoch, and quorums and steady targets of lines that started at or below it, have read $`S`$ as final, with its state, before block $`S + \lambda_2`$ is proposed. What starts before a block $`y`$ is proposed and lasts two waits and Q1's bound ends before block $`y + \lambda_3`$ is proposed. |
| N3, epochs | Put $`\Delta = \lambda_1 + \lambda_2 + \lambda_3 - 1`$, $`Y = \Delta + \lambda_1`$ and $`Y' = \Delta + 8\lambda_1`$. Then $`\Theta_0 \ge Y'`$, and a note's entry in Q3 is $`Y`$: an epoch has more than $`X = Y + W 2^u + (2u + 1)\Theta_0`$ blocks. |
| N4, sessions | A served first session that opened once Q1's bound held has its CERT, SIG or END within Q2's bounds on time, or closes before. For each trial, given the past at the time when an honest process first reads its MSG 1, the chance that an honest member settles all its sets with no signature before any miss is at most $`\bar{p} \lt 1`$. |
| N5, the sequencer | To keep a task or request is to keep it from some time on until its result, which for a signing task is the signature on the request $`V`$ of part (g). For each open session the sequencer keeps one output from each position of the committee, beside the objects of R5 and D8, forms each entry that these make valid, after the wait of D12 or S2, and enters each valid SIG that it is sent. |
| N6, outputs | While a process approves a task and the signing committee of the output that the task names, it does not drop that output once it has it. |

Because Q2 continues to hold as $`\Theta_0`$ grows, N3 needs nothing beyond epochs that are long enough. The bounds apply to heights under $`2^{56}`$ and to numbers, and $`W`$ plus the tick, under $`2^{64} - 1`$ (A10, A11). Within that range the level is less than 64. Because $`g \lt 128`$, $`\kappa`$ also stays under its cap.

## 2. The theorem

Put $`m = 2u`$ on a chain and $`m = g(u + 1)`$ under a sequencer. After the step of box L at the tick that a claim names, let $`C`$ be the length of a line's clock, and $`A`$ the sum of $`W`$ and the ticks for which its clocks have run since its last start or last SIG. Then $`C \le A`$ (Lemma 7). Put

```math
\beta_n(k) = \binom{n + k}{k} \bar{p}^{\,k},
```

which tends to 0 as $`k`$ grows.

**Theorem.** Take section 1.<sup>[proof](#6-proof-of-the-theorem)</sup> On a chain, for a line that starts in block $`F`$, put $`e = \max(F, h_0 + 2L) + 2Y - 1`$.

- (a) Key generation and the resharing from its blank output each have a CERT by height $`e + C + (m + 1)\Theta_0`$, with $`C`$ at $`e`$.

- (b) An epoch's resharing that is not barred and starts in a block $`E \ge h_0 + 2L`$ has a CERT by height $`E + X - 1`$, so the epoch's last block installs its output.

- (c) Let block $`E - 1`$ end an epoch and install an output (B6) whose signing line started at or above $`h_0`$, with $`E \ge h_0 + 2L`$. Given the past at $`E - 2`$, the chance that no SIG enters in blocks $`E`$ to $`E + X - 1`$ is at most $`1 - (1 - \bar{p})^{Y + m + 2}`$. If the new epoch has more than $`X' = Y + 3W 2^u + (m + k')\Theta_0`$ blocks, the chance, given the same past, that none enters in blocks $`E`$ to $`E + X' - 1`$ is at most $`\beta_{m+1}(k')`$. Let $`\vartheta`$ be the first bound, or the second if all epochs are this long.

- (d) Let $`t`$ read only the past, and let a slot hold a message after block $`t \ge e`$, with $`e`$ and $`C`$ of the installed output's signing line. The chance that the blocks above $`t`$, up to $`t + 3C + (m + k)\Theta_0`$, hold neither a SIG nor an install is at most $`\beta_{m+1}(k)`$.

- (e) Let $`t \ge h_0 + 2L`$ read only the past, and let an output be installed by height $`t`$. Let $`s`$ be the spacing of due blocks, and put $`\ell = 4(s + 2Y) + 3A + (m + k)\Theta_0`$, with $`A`$ of the installed output's signing line at $`t`$. The chance that no SIG enters above $`t`$, up to $`t + (j + 2)\ell`$, is at most $`\vartheta^j + (j + 2)\beta_{m+1}(k)`$. If block $`t`$ holds a SIG, then $`A = W`$.

The first bound of (c), the only one for short epochs, weakens fast as $`Y`$ grows. [Section 7](#7-what-the-premises-are-for-and-limits) works out its value. The second bound is available once epochs exceed $`X'`$ blocks.

Under a sequencer, take a line that it keeps, with span $`\sigma`$. Let $`t_0`$ be a tick after the line's last start at Q4's last process, after the last start, stop or new life at a good position of the line's committees, and from which Q1 holds, and Q4 but for its clause on requests. Such a tick exists by N1 and N5.

- (f) A resharing or key generation has a CERT by tick $`t + C + (m + 1)\Theta_0`$, for $`t = t_0 + 4\sigma`$.

- (g) In a signing line, let the sequencer keep a request $`V`$ that meets Q4's first case. Let $`r`$ unsigned requests lie before it after the step at $`t_1 = t_0 + 3\sigma`$, let Q4's cases hold from $`t_0`$ on for $`V`$ and for these, and take $`A`$ at $`t_1`$. Until $`V`$ is signed, the wanted request is one of these $`r + 1`$, each in one *turn* at most, which runs from a tick $`\tau \ge t_1`$ until the request is signed, moved or dropped. A turn in Q4's second case ends by $`\max(\tau, t_1 + A) + 2W + 5\sigma`$. One in the first case outlasts $`\tau + 2\sigma + 4C + (m + k)\Theta_0`$, with $`C`$ at $`\tau + 2\sigma`$, with chance at most $`\beta_{m+2}(k)`$. The chance that $`V`$ is unsigned at $`t_1 + 9A + (r + 1)(10W + 25\sigma + (m + k)\Theta_0)`$, while each turn in the first case that has ended did so at a SIG of this line, is at most $`(r + 1)\beta_{m+2}(k)`$.

Each chance is that of the stated event together with the premises and no miss up to the last tick named. Here $`h_0`$, $`E - 2`$, $`t_0`$ and $`V`$ are fixed ahead or read only the past, and that no start follows them is among the premises. The chances of (g) are given the past at $`t_1`$. The bounds of (e) and (g) tend to 0 as $`j`$ and $`k`$ grow. *For ever* and *chance 1* in Theorem 5 are these limits, read with numbers and clocks unbounded, in the union over all $`h_0`$ and $`t_0`$. A run meets a miss or a cap on numbers at last, so the finite bounds carry the claim.

Sections 3 and 4 establish that a chain and a sequencer serve full sessions. Section 5 then puts a bound on the effect of box L on a line, and the theorem itself is proved in section 6.

## 3. A chain serves full sessions

On a chain $`N \le T + f`$, so $`a = N - T`$, $`g = 2`$, and each cut of case (ii) adds 1 to $`\kappa`$. A block that is final before block $`h`$ is proposed lies below $`h`$.

**Lemma 1 (notes).** Let $`p`$ sit in the quorum of a line that starts in block $`F`$, and let $`x \ge \max(F, h_0 + 2L)`$. If heights $`x`$ to $`x + Y - 1`$ lie in one epoch, the state after block $`x + Y - 1`$ holds the life of $`p`$'s process, and in any case the state after block $`e`$ does, both unless the line has closed. The life then stays while the line is open.

*Proof.* A note on an older life of $`p`$ was signed before the last restart, so it names a block below $`h_0`$, and it is valid up to height $`h_0 + L`$ at most (B3, which an honest voter tested). So above $`h_0 + L`$ only notes on the newest life enter, and that life stays once it is in. Take a steady block $`h`$ among the $`\lambda_1`$ heights from $`x + \Delta`$ on, with leader $`V`$, and suppose that the state after $`h - 1`$ lacks the life while the line is open. Then $`p`$'s last note, if the state shows one, entered at or below $`h_0 + L`$, so B3's spacing passes from $`x`$ on.

1. The $`\lambda_1`$ heights from $`h - \Delta \ge x`$ to $`h - \lambda_2 - \lambda_3`$ hold a steady block $`S`$ of this epoch. Both $`V`$ and $`p`$ have its state before block $`S + \lambda_2`$ is proposed.

2. Within a wait $`p`$ signs a note on a height from $`S`$ up, and within another it hands such a note, on a height $`j`$, to the epoch's voters (B3, B4). $`V`$ has it before $`h`$ is proposed, and $`S \le j \lt h`$.

3. From then until it proposes $`h`$, the newest final block $`\phi`$ whose state $`V`$ has lies from $`S`$ to $`h - 1`$. If $`j \le \phi`$, the note lies at most $`\Delta \lt L`$ heights below the child of $`\phi`$. If not, $`j`$ lies under $`\Delta`$ heights above $`\phi`$. The party sits in the line there and the spacing passes, so B4 keeps the note. It replaces a note on an older life, which names a lower height, and only a higher note of $`p`$ replaces it, for which this step holds too.

4. The kept note names an ancestor of $`h`$ at most $`\Delta`$ heights below, so $`V`$ takes it (B4, and Q3's room).

So the life is in by $`h \le x + Y - 1`$. For the second claim put $`x_0 = \max(F, h_0 + 2L)`$. If an epoch starts in a block $`E`$ with $`x_0 \lt E \lt x_0 + Y`$, take $`x = E`$, since an epoch has more than $`Y`$ blocks. $`\square`$

**Lemma 2 (records).** Let a process $`p`$ of the quorum of a line that starts in block $`F`$ hold, before a block $`x \ge \max(F, h_0)`$ is proposed, a record $`R`$ that is valid on the state of its top block. Call the session, kind and index of $`R`$ its *place*. If heights $`x`$ to $`x + Y' - 1`$ lie in one epoch, one of these blocks or an earlier one carries a record at that place or closes the session. In any case a block below $`x + 2Y'`$ does.

*Proof.* By Table 1 of the rules and R16, the states on which a record is valid form one run of heights, which ends when its place is filled or its session closes. All valid records at one place have the same run, since their other tests read no state. A state has at most 8 places at which a record can be valid. It holds the line of key generation or of the blank output alone, or the installed output's signing line with at most one more (B5, B6, L1). A signing line has at most 4 places: a DEAL in each session, and a SIG and an END in the first. Another line has a DEAL, FIX, CERT and END in its one session.

Suppose that the place stays open. The first steady block $`S \ge x`$ lies below $`x + \lambda_1`$. Once $`p`$ and the epoch's steady voters have its state, $`p`$ sends $`R`$ again within a wait (B4, R14). So each steady voter keeps a record at that place from before block $`x + \Delta`$ is proposed. A steady block from $`x + \Delta`$ on takes the valid record that its leader has kept longest. If that record has another place, it was kept before block $`x + \Delta`$ was proposed, so it was valid on a state below $`x + \Delta`$, and it is valid on the block's parent. Then it is valid on the state after $`x + \Delta - 1`$, at one of at most 7 other places, and each is filled once. So one of the first 8 steady blocks from $`x + \Delta`$ on fills the place of $`R`$. An epoch's last block passes over a record of the installed output's resharing line, and closes that line (B6). If an epoch starts less than $`Y'`$ heights above $`x`$, count from its first block, since it has more than $`\Theta_0 \ge Y'`$ blocks. $`\square`$

**Lemma 3 (service).** A full session $`S`$ of a line that is not barred, opened in a block $`o \ge h_0`$, is served, with delays of $`\lambda_1 + \lambda_2`$ heights for reading and $`2Y'`$ for records.

*Proof.* A listed life's note entered at or below $`o`$ and names a lower block that its process read. So the process reads $`o`$ and each later block in turn (B2), and has the state of a block $`b`$ before block $`b + \lambda_1 + \lambda_2`$ is proposed (N2). A steady target does the same, or its start state gives it the OPEN and the entries so far (B2, step 4). All compute one state for each height, which gives one entry for each kind and index (R16) and MSGs in order (L4). They approve the task and each message (B8, Q3). They get the output from a CERT in a block or from a node (B9, Q3). A member holds it, since the CERT passed S5 and its signing committee is approved (S7, Q3), and its share passes (Lemma 13 (d)). These tests are the same for all sessions of the line. A later session has a higher number (L3), the process reads it no earlier than $`S`$, and it joins the lowest first (L6), so J4's number never passes $`S`$. Only the log's close erases $`S`$ (R16), since L6 would draw a new life. Lemma 2 gives the third item. $`\square`$

## 4. A sequencer serves full sessions

Write $`\Sigma`$ for Q4's last process and $`\delta`$ for Q1's bound, so that $`\sigma \gt 2\delta`$. After $`t_0`$ each good position has one process that runs on under one life, or none. Let $`\mathcal{G}`$ hold the first kind. By Q1 it has $`T`$ or more positions of the committee and $`N' - a'`$ or more of a target. A ping is *clean* if it names no request, or one that all of $`\mathcal{G}`$ approve until its span ends. Number the pings of the line from 1, the first that leaves after $`t_0`$.

**Lemma 4 (lists).** (a) From before ping 3 leaves, each process of $`\mathcal{G}`$ has the line's output, if there is one, and holds it with its share if it sits in the output's committee. (b) Its answer counts for each clean ping from ping 3 on. (c) At the end of the span of such a ping the current list holds $`T`$ lives of $`\mathcal{G}`$, and each listed life of $`\mathcal{G}`$ stays listed while the later pings are clean.

*Proof.* (a) An answer to ping 1 signs its digest, so an answer that counts for the party of $`p \in \mathcal{G}`$ comes from $`p`$, which was then ready (W1). If none counts, message 33 leaves after ping 2 (W3) and arrives within $`\delta`$, with the CERT on which $`\Sigma`$ holds the output. $`p`$ approves the signing committee (Q4), so it holds the output too (S7), and its share passes (Lemma 13 (d)). In both cases it keeps the output (N6).

(b) $`p`$ approves the task (Q4) and has its committees (R15), so it is ready at a clean ping. The ping's number lies above each that $`p`$ has answered in the line, since the clock rises across restarts (Q4) and only this sequencer's link brings pings of the line (W1, A11). Only a higher number replaces a ping that waits, and none leaves before the span ends. Ping and answer pass within $`2\delta`$, and the answer is the first for this ping on the link of $`p`$'s party.

(c) If at most $`T + a`$ lives of the committee have runs, all are listed, those of $`\mathcal{G}`$ among them. Else $`T + a`$ are listed, and at most $`a`$ are not good (Q1). The other $`T`$ answered a ping that left after $`t_0`$, so they lie in $`\mathcal{G}`$. Unbroken runs keep their order, and a new run ranks below them. So the count of lives above an unbroken one never grows. $`\square`$

The quorum of a session that opens on such a list is any $`T`$ of its lives from $`\mathcal{G}`$.

**Lemma 5 (service).** Let $`\Sigma`$ open a session $`S`$ on a list of Lemma 4 (c). In signing let its MSG 1, if it comes, name a request that all of $`\mathcal{G}`$ approve until the SIG. Then $`S`$ is served, with delays of $`\delta`$ for reading and of two waits and $`\delta`$ for entries.

*Proof.* Let $`S`$ have number $`n`$, and take $`p \in \mathcal{G}`$. It has the output and the committees, so it reads each field of open OPENs at arrival (A11). The numbers of $`\Sigma`$ lie above those of earlier processes of its key (Q4). So a field whose highest number is $`n`$ or more left $`\Sigma`$ once $`S`$ had opened, and it lists $`S`$ while $`\Sigma`$ holds $`S`$ open (W3). Such a field leaves as $`S`$ opens (A11), and the first one that $`p`$ takes opens $`S`$ there. From then on $`p`$ ignores each field with a lower highest number, and an empty field closes only a session that $`\Sigma`$ has closed (W4). A message of another sequencer that names $`S`$ is refused, but for a CERT in message 33, which erases nothing (A11, R16). So $`S`$ stays open at $`p`$.

$`\Sigma`$ writes one entry of each kind and index, and sends it with such a field (R16, W3). An entry that waits for an earlier one is kept, under a cap for $`\Sigma`$ and $`S`$ that is no lower than the plan's count of names (R14), which passes the 8 entries that $`S`$ can have up to its first SIG. J4 and J5 pass as in Lemma 3, since a field that opens a later session lists $`S`$. Each span lets $`p`$ join one session of $`\Sigma`$, and only sessions that arrived earlier go first (W4). Steady processes send their objects, outputs and signatures again after each wait (R14). $`\Sigma`$ keeps them apart from those of other positions, and forms or enters the entry (N5). $`\square`$

**Lemma 6 (what N4 adds).** A served first session gets its CERT, or a SIG or END once MSG 1 waits, unless a cut or B6 closes it. So N4 adds only bounds on time and on chance.

*Proof.* Suppose that it never closes and gets no SIG. Items 1 and 2 of the rules' section 4, and item 3 on a chain, are parts of being served. The proofs of Lemma 18 and Theorem 4 (b) read item 3 only for entries that steady processes form from their own objects: $`T`$ last statements, $`N' - a'`$ acknowledgements, $`T`$ endorsements. So Theorem 4 holds under a sequencer too, and gives a CERT. In signing, Theorem 4 (a) gives each member of the quorum a signature on MSG 1 or no result. A holder of a signature submits it. If none has one, all $`T \ge f + 1`$ report (L6), which makes an END. $`\square`$

## 5. Box L

**Lemma 7 (clocks, ends and trials).** (a) A line reaches level $`i`$ only after its clocks have run $`W(2^i - 1)`$ ticks in all since its start or last SIG. So $`C \le A`$, and the level is at most $`u`$ while the clocks have run under $`\Theta_0`$ ticks. (b) END closes no resharing or key generation. (c) Take the trials of a line after a tick that reads only the past, given the past there. The chance that $`k`$ of the first $`n + k`$ fail is at most $`\beta_n(k)`$, and the chance that one of the first $`n`$ fails is at most $`1 - (1 - \bar{p})^n`$.

*Proof.* (a) A cut adds at most $`g - 1`$ to $`\kappa`$, so the level rises by at most 1. Each lower level $`i'`$ thus had a cut of case (ii), after a clock of $`W 2^{i'}`$ ticks, and these clocks ran one after the other. Also $`W(2^{u+1} - 1) \ge W 2^u \ge \Theta_0`$. (b) An END holds a report of an honest member, which finds no result only by a miss (Lemma 11).

(c) Let a trial fail, and let $`h`$ be an honest member that reported. The log has only MSG 1 of this session (L4), so $`h`$ can hold no other (Lemma 2 (c) of the proof, E1). It has settled each set. If a set gave a signature, no later set could settle (C1, C2), so that set is the last, and $`h`$ has a signature on a MSG that lacks its SIG, which bars the report (L6). So $`h`$ settled all sets with no signature before any miss. The session had a live attempt, so $`h`$ read MSG 1 (C2), and this is the event of N4. A trial takes MSG 1 only after the tick and after the trial before it has closed, so the past in N4 holds the past at the tick and fixes which earlier trials failed. Hence $`k`$ given trials all fail with chance at most $`\bar{p}^{\,k}`$, and none of $`n`$ fails with chance at least $`(1 - \bar{p})^n`$. $`\square`$

**Lemma 8 (a settled line).** From tick $`t`$ on let each current list hold $`T`$ lives, and let each session that opens after the step at $`t`$ be served and keep its quorum in each later list. (a) A resharing or key generation has a CERT by $`t + C + (m + 1)\Theta_0`$, unless B6 closes it first. (b) In signing let a message be wanted at each step. If the line is open and no SIG has entered after $`t`$ up to $`t + 3C + (m + k)\Theta_0`$, then $`k`$ of the first $`m + k + 1`$ trials after $`t`$ have failed.

*Proof.* L2 and L3 run at each step, so the line holds its count of sessions, and in signing a MSG waits after each step (L4, since SIG 64 closes its session). The first session after the step at $`t`$ closes by $`t + C`$ (L2, L5). A second one that was open then closes within $`2C`$ more, since the level has risen by at most 1. Call a session *late* if it opened after the step at $`t`$. Once the first session is late, all open ones share a quorum's $`T`$ lives with the list, so no cut is of case (i).

A late first session has a clock that starts at a tick $`\mu`$, that of its OPEN or of its MSG 1, which is not before its OPEN. By N4 it has its CERT, SIG or END by $`\mu + \Theta_0`$, or has closed. On a chain a block takes its record before box L, so a cut needs a clock under $`\Theta_0`$, a level under $`u`$ and $`\kappa \lt 2u`$. Under a sequencer a cut can come before an entry of the same tick, so it needs a clock of at most $`\Theta_0`$, a level of at most $`u`$ and $`\kappa \lt g(u + 1)`$. Each cut raises $`\kappa`$, and only a SIG lowers it, so at most $`m`$ late first sessions are cut. The next session is first in the same step. In (a) no END comes, so one of the first $`m + 1`$ has its CERT. In (b) each late first session is a trial, at most one other trial comes before them, and $`k`$ of the first $`m + k`$ end by END. $`\square`$

## 6. Proof of the theorem

**The chain.** From $`e`$ on each list of a line that is not barred holds its quorum (Lemma 1), so later sessions are full and served (Lemma 3).

(a) Only a CERT ends these lines (B6, A10), and Lemma 8 (a) applies at $`e`$.

(b) Lemma 1 with $`x = E`$ gives the quorum's lives by $`e' = E + Y - 1`$. At $`e'`$ the line is under $`Y \le \Theta_0`$ heights old, so $`C \le W 2^u`$. Lemma 8 (a) gives the CERT by $`e' + W 2^u + (2u + 1)\Theta_0 = E + X - 1`$, below the epoch's last block.

(c) The line has taken no MSG before block $`E - 1`$ (B7), so $`\kappa = 0`$ there. That block is due and fills a slot, and whether it installs is fixed by the state after $`E - 2`$ (B6). Suppose that no SIG enters up to $`E + X - 1`$, and that none of the first $`Y + 2u + 2`$ trials fails. Then the slot stays full, each first session is a trial, and none of these trials ends by END. The quorum's lives are in by $`e' = E + Y - 1`$. At most $`Y \lt \Theta_0`$ heights of clocks have run by then, so a cut closes the first session above $`e'`$ and by $`e' + W 2^u`$. A session that lacks a life of the quorum is stale there, so each session that the cut leaves is full, and it opened at or above $`h_0`$. As in Lemma 8, at most $`2u`$ cuts follow, and the next session has its SIG by $`E + X - 1`$, against the assumption. L4 names at most one MSG in each of the $`Y + 1`$ blocks from $`E - 1`$ to $`e'`$, so this reads no further trial. Lemma 7 (c) at $`E - 2`$ gives the first bound.

For the second, $`C \le W 2^u`$ at $`e'`$, the slot stays full while no SIG enters, and no install comes below the epoch's last block. So Lemmas 8 (b) and 7 (c) apply at $`e'`$.

(d) Only a SIG empties a slot, and only an install closes the line (B6, B7). Lemmas 8 (b) and 7 (c) apply.

(e) Each install above $`t`$ ends an epoch (B5, B6). Suppose first that these heights hold $`j + 2`$ installs. The output of the second and of each later one got its CERT above the first, so its signing line started above $`t`$. The blocks that (c) names lie below the next install, so the event of (c) holds at $`j`$ installs in a row. The past just below an install fixes these events for the earlier ones, so the chances multiply.

Else the installs cut these heights into at most $`j + 2`$ gaps, and one has $`\ell`$ heights or more: $`t`$ or one of the first $`j + 1`$ installs above it is a height $`t'`$ with no install above it and below $`t' + \ell`$. Put $`t'' = t' + s + 2Y - 1`$, which reads only the past. A multiple of $`s`$ lies above $`t'`$ and at or below $`t''`$, so a slot holds a message (B7). The installed output's line started at or below $`t'`$, so $`e \le t''`$. Its clocks have run at most $`A - W + s + 2Y - 1`$ heights, since a line that is installed at $`t' \gt t`$ took no MSG below $`t'`$ (B7). So $`C \lt A + s + 2Y`$ and $`t'' + 3C + (m + k)\Theta_0 \lt t' + \ell`$, and the event of (d) holds at one of $`j + 2`$ places. A SIG in block $`t`$ sets the count of ticks in $`A`$ to 0, and so does an install there.

**The sequencer.** (f) No ping names a request (A4), so all are clean. Ping 3 leaves by $`t_0 + 3\sigma`$, and its span ends by $`t`$. Lemmas 4, 5 and 8 (a) apply.

(g) Let $`V`$ be unsigned, so that a message is wanted at each step. From ping 3 on each ping that names $`V`$ is clean and has $`T`$ answers that count (Lemma 4 (b)), so W2 does not move it after $`t_1`$. New and moved requests go behind it, so none joins those before it, and none of them is wanted twice. (So a late enough $`t_0`$ meets the terms of (g).) Take a turn on $`V'`$ from $`\tau`$, which reads only the past, and suppose that it lasts up to the tick claimed. The first ping after $`\tau`$ and all later ones name $`V'`$, the span of the first ends by $`t = \tau + 2\sigma`$, and each MSG after $`\tau`$ names $`V'`$.

*The first case.* After $`t`$ only the MSG that waits there can get a SIG, by $`t + C`$, and the clock is then $`W \le C`$. The pings are clean, so Lemmas 4 and 5 give the premises of Lemma 8 (b), from $`t`$ or from that SIG on. If it was SIG 64, one more trial comes first. So $`k`$ of the first $`m + k + 2`$ trials after $`t`$ have failed by $`t + 4C + (m + k)\Theta_0`$, and Lemma 7 (c) bounds the chance.

*The second case.* Fewer than $`T - a`$ good positions approve $`V'`$. Since W2 does not move it, each of these pings has $`T`$ answers that count, so L2 and L3 run at each step from $`t`$ on. Let $`S_1`$ be the first session after the step at $`t_1`$, if there is one. Each cut closes the first session, so while $`S_1`$ is open no cut has come since $`t_1`$. If it is open at $`t`$, its waiting MSG was named by $`t_1`$, with a clock that has run by $`t_1 + A`$, or at a later SIG, with a clock that has run by $`t + W`$. By then $`S_1`$ is closed or this MSG has its SIG, and the next MSG names $`V'`$, gets no SIG and has the clock $`W`$. So $`S_1`$ is closed by $`t' = \max(\tau, t_1 + A) + 2\sigma + 2W`$, and by then L3 has opened a session since that close, or since $`t_1`$ if there was no $`S_1`$.

The field that leaves with it, or a later one, reaches each process of $`\mathcal{G}`$ within $`\delta`$ and closes for good all sessions that it does not list, those of earlier starts and earlier processes of the sequencer too (W4). A session in such a field was not first before $`t_1`$, and $`V'`$ has been kept unsigned since, so it has no SIG on $`V'`$. Hence at the first ping after $`t' + \delta`$ a good position is ready only if it approves $`V'`$ (W1). With $`T`$ answers the list would hold $`T`$ or more lives that answered it, at most $`a`$ of them not good (W1, Q1). So this ping has fewer, and W2 moves $`V'`$ by $`t' + 3\sigma`$.

*The sum.* Let each turn in the first case keep its bound, which fails with chance at most $`(r + 1)\beta_{m+2}(k)`$, and end at a SIG of this line, if it ends. Put $`\omega = 2W + 5\sigma`$, and cut the turns into *stretches* of $`n \ge 0`$ turns in the second case and one in the first. Take the first stretch that ends above $`t_1 + A`$. Its $`n`$ turns end by $`t_1 + A + n\omega`$, the clock of its last turn is at most $`2A + n\omega + 2\sigma`$, and so it ends by $`t_1 + 9A + 5n\omega + 10\sigma + (m + k)\Theta_0`$. Each later stretch starts at a SIG above $`t_1 + A`$, its last clock is at most $`W + n\omega + 2\sigma`$, and it lasts at most $`5n\omega + 4W + 10\sigma + (m + k)\Theta_0`$ ticks. So each turn adds at most $`10W + 25\sigma + (m + k)\Theta_0`$, and the turn of $`V`$ ends only with its signature. $`\square`$

## 7. What the premises are for, and limits

The first four items cover N1, N3, N5 and N6, one item each. Each gives an execution that fails when that premise is dropped. The items after them set out the theorem's limits.

- *N1.* In this play Q1 is kept only from block $`E`$ on. The play shows that $`h_0`$ must lie above each new life, not merely above each start. The setting is 3 of 4, with $`W = \Theta_0`$ and $`L \gt 2\Theta_0`$. Each of three processes twice joins and erases a barred resharing of the previous epoch. In doing so they draw new lives under L6 below block $`E`$, after notes on their older lives entered $`L`$ heights below $`E + \Theta_0 - 1`$ (one) and $`E + 2\Theta_0 - 2`$ (two). The spacing of B3 delays the new notes until these heights. The cheater enters a new life at the first of them. On each occasion case (i) cuts the resharing. Its CERT may come as late as $`E + 3\Theta_0 - 2`$, beyond an epoch of $`X + 1 = Y + 2\Theta_0 + 1`$ blocks. In a build that erases whenever approval lapses, a task with a joined open session under a sequencer may be withdrawn, for instance after a refresh. Any such withdrawal counts as a restart.

- *N3.* Here the play shows why $`\Theta_0 \ge Y`$ is needed. The rest, up to $`Y'`$, is there for the length of an epoch in Lemma 2. Set $`W = \Theta_0 \gt 2`$, which gives $`u = 0`$, and suppose a note takes $`Y = 2W + 2`$ heights to enter. The installed output gets its CERT just below block $`E`$. At that CERT one listed position stops, while one process of the quorum starts for the first time. Resharings on lists that lack its life stall. There are cuts at $`E + W`$ and $`E + 2W`$, and the life enters at $`E + 2W + 1`$. The third clock runs until $`E + 4W`$. As a result the CERT can be delayed until $`E + 5W`$, beyond an epoch of $`X + 1 = 4W + 3`$ blocks.

- *N5.* If a sequencer kept only the first output of a session, it would keep a cheater's false one and be unable to form a CERT.

- *N6.* Set R14's cap to 1. Have a sequencer keep a second line, on another output, whose single request the processes refuse. Suppose the processes started after both outputs were made. If in each span its message 33 comes after that of the first line, it pushes this line's output out before the next ping. Consequently no process is ever ready, and the list never holds $`T`$ lives. On a chain the output is kept by R14 itself.

- *Barred lines* require neither a running process nor approval. Their 4 places are counted in the proof of Lemma 2 (records). Should one get a CERT, (b) and (c) hold after the install. The reason is that a quorum has to run only from the start of the line it belongs to.

- *Short epochs.* As $`Y`$ increases, the first bound of (c) rapidly loses strength. Take $`u = 0`$ and $`Y = 40`$, with one attempt per session at the mean rate ($`\bar{p} = 0.8147`$, [computed](../code/calc/gyre/async_rate.py)). The chance of a SIG that the bound then guarantees is only $`(1 - \bar{p})^{42} = 2^{-102}`$, which makes it nearly vacuous. With nine live attempts kept in each session, that chance is $`2^{-10.4}`$. Epochs longer than $`X'`$ blocks fall under the second bound of (c) instead.

- *Requests* that fall under neither case of Q4 can halt a line ([limits of the rules](../specs/gyre-async.md#9-limits)). Part (g) adds up the turns only when no turn in the first case ends at a drop or at a signature from another line. Otherwise every turn is bounded separately, at the clock that it meets. Part (e) makes no promise of a signature on any particular due block.

- $`\Theta_0`$, $`\Theta_1`$ and $`\bar{p}`$ are premises. $`\Theta_0`$ has to cover fetching the output. Under a sequencer it also has to cover waiting for a join, which happens once per span. Inside the black box a live attempt passes with some chance $`p`$ that depends on nothing but the key, the message and $`H`$ ([Theorem 4 (c)](gyre-async.md#2-the-claims)). It follows that there, unless SampleInBall runs out (Lemma 11), $`\bar{p}`$ is the largest $`(1 - p)^n`$ over the keys and messages in use, with $`n`$ the least count of live attempts. A count $`n \gt 1`$ requires that a session with fewer live attempts be read as a miss. What values the two bounds on time take is [open](gyre-async.md#10-open-points).
