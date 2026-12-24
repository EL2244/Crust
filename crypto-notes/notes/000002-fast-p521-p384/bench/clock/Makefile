# make        builds; BENCH is the directory of the benchmark program (adapter.h); SLOTS the issue width (5; 6 on Golden Cove and Zen 4)
# make run    runs every experiment (SECS seconds each) into results/$(NAME); what the processor cannot execute is left out; SIBLING: the other thread of the first core
BENCH ?= ..
SLOTS ?= 5
NAME ?= this-machine
CORES ?= 1 2 3
SECS ?= 90
CFLAGS = -O2 -fno-tree-vectorize -mno-avx -Wall -I$(BENCH)
all: clock counted rows reach
clock: clock.c streams.S streams.h
	$(CC) $(CFLAGS) -o $@ clock.c streams.S -ldl -lm
counted: counted.c streams.S streams.h
	$(CC) $(CFLAGS) -o $@ counted.c streams.S -ldl -lm -lpthread
streams.S streams.h: gen.py
	SLOTS=$(SLOTS) python3 gen.py
rows: rows.c gen_rows.py
	python3 gen_rows.py
	$(CC) -O2 -o $@ rows.c rows.S
reach: reach.c
	$(CC) $(CFLAGS) -Wno-unused-function -o $@ reach.c -lpthread
run: all
	for e in levels wake trace rule5 fine5 deep5 rule4 deep4 dirty; do bash run.sh results/$(NAME) "$(CORES)" $(SECS) $$e || exit 1; done
	for c in $(CORES); do ./rows $$c > results/$(NAME)/rows-$$c.csv || rm results/$(NAME)/rows-$$c.csv; done
	./reach $(word 1,$(CORES)) $(SECS) > results/$(NAME)/reach-alone.csv
	FENCE=1 ./reach $(word 1,$(CORES)) $(SECS) > results/$(NAME)/reach-fenced.csv
	$(if $(SIBLING),./reach $(word 1,$(CORES)) $(SECS) $(SIBLING) > results/$(NAME)/reach-busy.csv)
	python3 show.py $(NAME) levels wake trace rule
clean:
	rm -rf clock counted rows reach streams.S streams.h rows.S __pycache__
